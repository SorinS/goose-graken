#!/usr/bin/env python3
"""Check rows of the byte decoder (Doppio/Bytes/Decode.lean) against two disassemblers.

The decoder is trusted by the byte check: it is the claim that a processor reads these bytes
as these instructions. For each row named below, this script writes the bytes of the row's
opcode after each prefix set of PREFIXES (and the row's own prefix sets), with every ModRM byte
(and after it the SIB bytes of SIBS where the ModRM byte asks for one, the displacement it asks
for, and the immediate of the row), and has them disassembled by LLVM (llvm-mc --disassemble,
one run per instruction) and by GNU binutils (objdump -D -b binary, AT&T with suffixes). A row
without ModRM (an opcode alone, or eight with a register in the low three bits, `+r`) is written
after each prefix set with its immediate or relative target at the edges of its field.
tools/decoder/CrossCheck.lean (lake env lean) then decodes each with Doppio.Bytes.decode and
reads each disassembler's AT&T text with Kraken's AT&T parser: where the decoder gives an
instruction, it must be both disassemblers' (the same value of Kraken's syntax, immediates
modulo their width) and take as many bytes. An instruction whose text Kraken's parser cannot
read (a spelling or a form Kraken does not have) is not compared, and is listed apart, to be
checked by hand. Where the decoder gives none, the instructions are counted by why (`reason`),
with what the disassemblers make of one of them. It exits nonzero if any instruction is read
otherwise.

Usage:  tools/decoder/crosscheck.py [ROW...]      ROW: a key of ROWS (default: all of them)
        LLVM_MC=path, OBJDUMP=path (a GNU objdump for x86-64) pick the disassemblers;
        KEEP=file.tsv keeps the table CrossCheck.lean reads.
"""

import concurrent.futures
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def row(op, imm=0, modrm=True, plus_r=False, rel=False, more=()):
    """A row of the decoder: its opcode bytes; the bytes of its immediate (a number; 'z' for 2 after
    66 without REX.W and 4 otherwise, Iz; or a dict by the register field of ModRM, /k, for a group
    whose members differ); whether it has ModRM, a register in the low three bits of the opcode
    (+r) or a relative target of one byte; and prefix sets of its own, tried besides PREFIXES."""
    return {"op": op, "imm": imm, "modrm": modrm, "plus_r": plus_r, "rel": rel, "more": [list(m) for m in more]}


ROWS = {
    "C0": row([0xC0], 1), "C1": row([0xC1], 1), "D0": row([0xD0]), "D1": row([0xD1]), "D2": row([0xD2]),
    "D3": row([0xD3]), "0FBE": row([0x0F, 0xBE]), "0FBF": row([0x0F, 0xBF]), "8D": row([0x8D]),
    "FF": row([0xFF]),
}
PREFIXES = [[], [0x66], [0x40], [0x41], [0x42], [0x44], [0x48], [0x49], [0x4C], [0x4F],
            [0x66, 0x41], [0x66, 0x48], [0xF2], [0xF3], [0x67]]
# every REX byte, for the rows without ModRM (their bits but W and B name nothing there)
REXES = [[b] for b in range(0x40, 0x50)]
ROWS.update({
    "FE": row([0xFE]), "90+r": row([0x90], modrm=False, plus_r=True, more=REXES), "FC": row([0xFC], modrm=False, more=REXES),
    "FD": row([0xFD], modrm=False, more=REXES),
    "F6": row([0xF6], {0: 1}), "F7": row([0xF7], {0: "z"}),
    "0FA3": row([0x0F, 0xA3]), "0FAB": row([0x0F, 0xAB]), "0FB3": row([0x0F, 0xB3]), "0FBB": row([0x0F, 0xBB]),
    "0FBA": row([0x0F, 0xBA], 1),
    "0FA4": row([0x0F, 0xA4], 1), "0FA5": row([0x0F, 0xA5]), "0FAC": row([0x0F, 0xAC], 1), "0FAD": row([0x0F, 0xAD]),
    "0FBC": row([0x0F, 0xBC], more=[[0x66, 0xF3], [0xF3, 0x66], [0xF3, 0x48]]),
    "86": row([0x86]), "87": row([0x87]),
    "68": row([0x68], "z", modrm=False, more=REXES), "8F": row([0x8F]),
    "B0+r": row([0xB0], 1, modrm=False, plus_r=True, more=REXES),
})
# the string moves and stores, after every REX byte and with rep (F3) before REX, 66 or both
STRING_PREFIXES = REXES + [[0xF3, 0x48], [0xF3, 0x41], [0xF3, 0x4F], [0x66, 0xF3], [0xF3, 0x66], [0xF2, 0x48],
                           [0xF3, 0x66, 0x48], [0x48, 0xF3], [0xF3, 0xF3], [0xF3, 0x67]]
ROWS.update({op: row([int(op, 16)], modrm=False, more=STRING_PREFIXES) for op in ("A4", "A5", "AA", "AB")})
ROWS["E3"] = row([0xE3], modrm=False, rel=True, more=REXES)
# SIB: no index (100) under a base rsp; no base (101) and no index, disp32 alone at mod 00; no index
# with a scale; an index without a base at mod 00 (lea eax, [rdi*4+disp32]); index and base
SIBS = [0x24, 0x25, 0x63, 0xBD, 0xF8]
DISP8, DISP32 = [0x80], [0x21, 0x43, 0x65, 0x87]  # -128, -0x789abcdf: sign extension
IMM = 0x9C
# and for the rows with an immediate, the counts at the edges, of ecx at each width
IMMS = [0x00, 0x01, 0x07, 0x08, 0x0F, 0x10, 0x1F, 0x20, 0x3F, 0x40, 0x7F, 0x80, 0xFF]
# the immediates of a row without ModRM, by their bytes
EDGES = {1: IMMS + [0x9C], 2: [0x0000, 0x0001, 0x7FFF, 0x8000, 0xFFFF, 0x9C9C],
         4: [0x00000000, 0x00000001, 0x0000007F, 0x00000080, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x9C9C9C9C]}


def rex_w(pre):
    return any(0x48 <= b < 0x50 for b in pre)


def imm_size(spec, pre, k):
    """The bytes of the immediate of a row after the prefixes pre, with the register field k."""
    n = spec["imm"]
    if isinstance(n, dict):
        n = n.get(k, 0)
    if n == "z":
        return 2 if 0x66 in pre and not rex_w(pre) else 4
    return n


def le(v, n):
    return [v >> (8 * j) & 0xFF for j in range(n)]


def operand_bytes(modrm):
    """The bytes after ModRM that ModRM asks for, one list per SIB choice."""
    mod, rm = modrm >> 6, modrm & 7
    if mod == 3:
        return [[]]
    tails = []
    for sib in (SIBS if rm == 4 else [None]):
        t = [] if sib is None else [sib]
        if mod == 1:
            t += DISP8
        elif mod == 2 or (mod == 0 and rm == 5) or (mod == 0 and sib is not None and sib & 7 == 5):
            t += DISP32
        tails.append(t)
    return tails


def cases(name):
    """The instructions of a row: (bytes, the number of prefix bytes)."""
    spec = ROWS[name]
    op = spec["op"]
    out = []
    prefix_sets = PREFIXES + [m for m in spec["more"] if m not in PREFIXES]
    if not spec["modrm"]:
        ops = [op[:-1] + [op[-1] + r] for r in range(8)] if spec["plus_r"] else [op]
        for pre in prefix_sets:
            for o in ops:
                if spec["rel"]:
                    out += [(pre + o + [d], len(pre)) for d in range(256)]
                    continue
                n = imm_size(spec, pre, 0)
                out += [(pre + o + le(v, n), len(pre)) for v in (EDGES[n] if n else [0])]
        return out
    for pre in prefix_sets:
        for modrm in range(256):
            n = imm_size(spec, pre, modrm >> 3 & 7)
            for tail in operand_bytes(modrm):
                out.append((pre + op + [modrm] + tail + [IMM] * n, len(pre)))
    for pre in ([], [0x66], [0x48]):
        for k in range(8):
            if imm_size(spec, pre, k) == 1:
                for i in IMMS:
                    out.append((pre + op + [0xC1 | k << 3, i], len(pre)))
    return out


def hexs(bs):
    return "".join(f"{b:02x}" for b in bs)


# the register a string store stores, by its width suffix
STOS_REG = {"b": "al", "w": "ax", "l": "eax", "q": "rax"}


def clean(text):
    """A disassembler's AT&T text as Kraken's parser reads it: no comment, single spaces, no %riz/%eiz
    (an index field of 100, no index), no REX prefix GNU names because no field of it is used (also
    after rep); the
    `*` of a call or jump through a register or memory dropped (Kraken writes `callq %rax`); and a
    string move or store without its operands when they are those of 64-bit addresses (Kraken
    writes `rep movsb`)."""
    text = text.split("#")[0].strip()
    text = re.sub(r"^(rex(\.[WRXB]+)?\s+)+", "", text)
    text = re.sub(r"^rep (rex(\.[WRXB]+)?\s+)+", "rep ", text)
    text = re.sub(r",%[re]iz(,\d)?", "", text)
    text = re.sub(r"\(\)", "", text)
    text = re.sub(r"\s+", " ", text.replace(", ", ","))
    text = re.sub(r"^((?:call|jmp)q?) \*", r"\1 ", text)
    m = re.fullmatch(r"((?:rep )?)movs([bwlq]) (?:%ds:)?\(%rsi\),(?:%es:)?\(%rdi\)", text)
    if m:
        return f"{m.group(1)}movs{m.group(2)}"
    m = re.fullmatch(r"((?:rep )?)stos([bwlq]) %(\w+),(?:%es:)?\(%rdi\)", text)
    if m and STOS_REG[m.group(2)] == m.group(3):
        return f"{m.group(1)}stos{m.group(2)}"
    return text


def llvm_one(llvm_mc, bs):
    """llvm-mc's reading of the bytes bs: its text if it reads them as one instruction (one line and no
    warning: what an instruction leaves over of them would be another line or a warning), '-' if it
    refuses the first byte (or wants more bytes), 'len<N: text' if it reads a shorter one there."""
    r = subprocess.run([llvm_mc, "--disassemble", "-triple=x86_64"],
                       input=" ".join(f"0x{b:02x}" for b in bs), capture_output=True, text=True)
    insns = [l.strip() for l in r.stdout.splitlines() if l.strip()]
    if re.search(r"^<stdin>:1:1: warning", r.stderr, re.M) or not insns:
        return "-"
    if len(insns) == 1 and "warning" not in r.stderr:
        return clean(insns[0])
    return f"len<{len(bs)}: {clean(insns[0])}"


def gnu_objdump():
    for cand in [os.environ.get("OBJDUMP"), "x86_64-elf-objdump", "gobjdump", "x86_64-linux-gnu-objdump", "objdump"]:
        if not cand or not shutil.which(cand):
            continue
        v = subprocess.run([cand, "--version"], capture_output=True, text=True).stdout
        if v.startswith("GNU objdump"):
            return cand, v.splitlines()[0]
    sys.exit("no GNU objdump (OBJDUMP=path); macOS's objdump is LLVM's, the same disassembler as llvm-mc")


SLOT = 32
GNU_LINE = re.compile(r"^\s*([0-9a-f]+):\t((?:[0-9a-f]{2} )+)\s*\t?(.*)$")


def gnu_all(objdump, allcases):
    """GNU's reading of each case: each in a slot of 32 bytes filled with nop (90), so that whatever
    objdump makes of a case, it is in step again at the next slot."""
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "cases.bin")
        with open(path, "wb") as f:
            for bs in allcases:
                f.write(bytes(bs + [0x90] * (SLOT - len(bs))))
        p = subprocess.Popen([objdump, "-D", "-b", "binary", "-m", "i386:x86-64", "-M", "suffix",
                              "--insn-width=16", path], stdout=subprocess.PIPE, text=True)
        first = {}
        for line in p.stdout:
            m = GNU_LINE.match(line)
            if not m:
                continue
            off = int(m.group(1), 16)
            if off % SLOT == 0:
                first[off // SLOT] = ([int(x, 16) for x in m.group(2).split()], m.group(3))
        p.wait()
    out = []
    for i, bs in enumerate(allcases):
        enc, text = first.get(i, ([], "(bad)"))
        text = clean(text)
        # GNU writes a relative target as the address it reaches in the file; llvm-mc and the decoder,
        # as the distance from the end of the instruction
        m = re.fullmatch(r"jrcxz 0x([0-9a-f]+)", text)
        if m:
            text = f"jrcxz {int(m.group(1), 16) - (i * SLOT + len(enc))}"
        if "(bad)" in text or not text:
            out.append("-")
        elif enc == bs:
            out.append(text)
        else:
            out.append(f"len={len(enc)}: {text}")
    return out


def main():
    rows = sys.argv[1:] or list(ROWS)
    for r in rows:
        if r not in ROWS:
            sys.exit(f"{r}: not a row of {', '.join(ROWS)}")
    llvm_mc = os.environ.get("LLVM_MC") or shutil.which("llvm-mc") or "/opt/homebrew/opt/llvm/bin/llvm-mc"
    lv = subprocess.run([llvm_mc, "--version"], capture_output=True, text=True).stdout
    llvm_version = next((l.strip() for l in lv.splitlines() if "version" in l), "llvm-mc")
    objdump, gnu_version = gnu_objdump()
    print(f"{llvm_version}; {gnu_version}")
    allcases = [(r, bs, n) for r in rows for bs, n in cases(r)]
    with concurrent.futures.ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as ex:
        llvm = list(ex.map(lambda c: llvm_one(llvm_mc, c[1]), allcases))
    gnu = gnu_all(objdump, [bs for _, bs, _ in allcases])
    keep = os.environ.get("KEEP")
    with tempfile.TemporaryDirectory() as tmp:
        tsv = keep or os.path.join(tmp, "crosscheck.tsv")
        verdicts = os.path.join(tmp, "verdicts.txt")
        with open(tsv, "w") as f:
            f.write("row\tbytes\tllvm\tgnu\n")
            for (r, bs, _), a, b in zip(allcases, llvm, gnu):
                f.write(f"{r}\t{hexs(bs)}\t{a}\t{b}\n")
        res = subprocess.run(["lake", "env", "lean", "tools/decoder/CrossCheck.lean"], cwd=ROOT,
                             env={**os.environ, "CROSSCHECK_TSV": os.path.abspath(tsv), "CROSSCHECK_OUT": verdicts})
        if res.returncode != 0:
            sys.exit("tools/decoder/CrossCheck.lean failed")
        with open(verdicts) as f:
            verdict = [l.rstrip("\n").split("\t") for l in f]
    if len(verdict) != len(allcases):
        sys.exit(f"CrossCheck.lean judged {len(verdict)} of {len(allcases)} instructions")
    wrong = unread_all = agree_all = refused_all = 0
    for row in rows:
        idx = [i for i, c in enumerate(allcases) if c[0] == row]
        agree = sum(1 for i in idx if verdict[i][0] == "agree")
        bad = [i for i in idx if verdict[i][0] == "wrong"]
        unread = [i for i in idx if verdict[i][0] == "unread"]
        refused = [i for i in idx if verdict[i][0] == "refused"]
        wrong += len(bad)
        unread_all += len(unread)
        agree_all += agree
        refused_all += len(refused)
        print(f"{row}: {len(idx)} instructions, {agree} read alike by the decoder, llvm-mc and objdump, "
              f"{len(bad)} not, {len(unread)} not compared, {len(refused)} refused by the decoder")
        ugroups = {}
        for i in unread:
            ugroups.setdefault(llvm[i].split(" ")[0], []).append(i)
        for mn, ix in sorted(ugroups.items(), key=lambda g: -len(g[1])):
            i = ix[0]
            print(f"    {len(ix):5}  not compared: Kraken's parser cannot read {mn}; e.g. {hexs(allcases[i][1])}: "
                  f"decoder {verdict[i][1]}, llvm-mc {llvm[i]}, objdump {gnu[i]}")
        groups = {}
        for i in refused:
            why = reason(row, allcases[i][1], allcases[i][2], llvm[i], gnu[i])
            groups.setdefault(why, []).append(i)
        for why, ix in sorted(groups.items(), key=lambda g: -len(g[1])):
            i = ix[0]
            print(f"    {len(ix):5}  {why}; e.g. {hexs(allcases[i][1])}: llvm-mc {llvm[i]}, objdump {gnu[i]}")
        for i in bad:
            print(f"    NOT ALIKE {hexs(allcases[i][1])}: decoder {verdict[i][1]}, llvm-mc {llvm[i]}, objdump {gnu[i]}")
    print(f"{len(allcases)} instructions; {agree_all} read alike by all three, {refused_all} refused by the decoder, "
          f"{wrong} that the decoder reads otherwise than llvm-mc or objdump, {unread_all} not compared")
    sys.exit(1 if wrong else 0)


def reason(row, bs, npre, llvm, gnu):
    """Why the decoder refuses an instruction a disassembler reads (or that both refuse)."""
    if llvm == "-" and gnu == "-":
        return "refused by both disassemblers too"
    spec = ROWS[row]
    pre, after = bs[:npre], bs[npre + len(spec["op"]):]
    k = after[0] >> 3 & 7 if spec["modrm"] else None
    mod = after[0] >> 6 if spec["modrm"] else None
    if row == "90+r" and 0xF3 in pre and bs[npre] == 0x90:
        return "F3 90: pause"
    if row == "0FBC" and 0xF2 in pre:
        return "F2 0F BC (F3 0F BC is tzcnt)"
    if row in ("A4", "A5", "AA", "AB"):
        if pre[:1] == [0x48]:
            return "REX before another prefix (the processor ignores it)"
        if pre.count(0xF3) > 1:
            return "F3 twice"
        if 0xF2 in pre:
            return "F2 before a string move or store (repne, for cmps and scas)"
        if 0x67 in pre:
            return "67 before it (32-bit addresses)"
        if 0x66 in pre and rex_w(pre):
            return "66 with REX.W (REX.W wins)"
        if 0x66 in pre and row in ("A4", "AA"):
            return "66 before an operation on bytes"
    if 0xF2 in pre or 0xF3 in pre:
        return "F2 or F3 before it (rep, repne)"
    if 0x67 in pre:
        return "67 before it (32-bit addresses)"
    if row in ("C0", "C1", "D0", "D1", "D2", "D3") and k == 6:
        return "/6, blank in Intel's map (AMD's second shl)"
    if 0x66 in pre and rex_w(pre):
        return "66 with REX.W (REX.W wins)"
    if row in ("F6", "F7") and k == 1:
        return "/1 of F6 and F7, blank in Intel's map (AMD's second test)"
    if 0x66 in pre and row in ("C0", "D0", "D2", "FE", "F6", "86"):
        return "66 before an operation on bytes"
    if 0x66 in pre and row == "0FBF":
        return "66 0F BF (movsx of a word to a word)"
    if row == "8D" and mod == 3:
        return "lea of a register"
    if row == "FF" and k in (3, 5):
        return "FF /3, /5: far call and jmp"
    if (row == "FF" and k in (2, 4) or row == "E3") and 0x66 in pre:
        return "66 before call, jmp or jrcxz (a 16-bit target to AMD, ignored by Intel)"
    if (row == "FF" and k == 6 or row in ("68", "8F")) and 0x66 in pre:
        return "66 before push or pop (16 bits)"
    if 0x66 in pre and row == "B0+r":
        return "66 before an operation on bytes"
    if row == "8F" and k != 0:
        return "8F /1 to /7, blank in Intel's map (AMD's XOP to objdump)"
    if row == "90+r" and 0x66 in pre and bs[npre] == 0x90:
        return "66 90 (llvm-mc reads nop, objdump xchg %ax,%ax)"
    if row in ("FC", "FD") and 0x66 in pre:
        return "66 before cld or std"
    return "other"


if __name__ == "__main__":
    main()
