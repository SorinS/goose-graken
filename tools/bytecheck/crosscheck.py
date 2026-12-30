#!/usr/bin/env python3
"""tools/bytecheck/crosscheck.py BYTE_CHECK EXECUTABLE ARG...: byte_check's reading of a linked file, against two
other readers of it.

Runs `BYTE_CHECK -v EXECUTABLE ARG...`, which must pass, and checks what it says it read against GNU binutils'
or LLVM's tools (READELF=, default readelf; OBJDUMP=, default objdump):

  - each file's symbol: `READELF -sW` must give the one defined symbol of that name the same address;
  - each instruction: `OBJDUMP -d`, over each file's code, must decode an instruction at the same address with
    the same bytes (so the same length): the bytes byte_check read there through the PT_LOAD segments, and
    where its decoder ended the instruction, are the bytes and the boundaries the disassembler finds;
  - each word and alignment of each table: `OBJDUMP -s` must show the same bytes at the same address.

It checks the reader, not the check: byte_check's verdict is its own. CI has neither tool, so it is run by hand,
on the fixtures and on the programs goose-lean's link test builds. Exits with 1 on any difference.
"""
import os
import re
import subprocess
import sys

READELF = os.environ.get("READELF", "readelf")
OBJDUMP = os.environ.get("OBJDUMP", "objdump")


def run(cmd):
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"{' '.join(cmd)}: exit status {r.returncode}\n{r.stdout}{r.stderr}")
    return r.stdout


def symbols(exe):
    """The defined symbols of .symtab (not .dynsym): name -> list of values."""
    out, inside = {}, False
    for l in run([READELF, "-sW", exe]).split("\n"):
        if l.startswith("Symbol table"):
            inside = "'.symtab'" in l
            continue
        f = l.split()
        if inside and len(f) >= 8 and f[0].endswith(":") and f[0][:-1].isdigit() and f[6] != "UND":
            out.setdefault(f[7], []).append(int(f[1], 16))
    return out


def disassembly(exe, start, stop):
    """Address -> bytes of each instruction objdump decodes in [start, stop) (continuation lines joined)."""
    insns, last = {}, None
    for l in run([OBJDUMP, "-d", f"--start-address={start:#x}", f"--stop-address={stop:#x}", exe]).split("\n"):
        # GNU objdump: "  addr:\tbytes \tmnemonic"; llvm-objdump: "  addr: bytes\tmnemonic"
        m = re.match(r"^\s*([0-9a-f]+):[ \t]+(.*)$", l)
        if not m:
            continue
        parts = m.group(2).split("\t")
        if not re.fullmatch(r"(?:[0-9a-f]{2} ?)+", parts[0].strip()):
            continue
        a, bs = int(m.group(1), 16), [int(x, 16) for x in parts[0].split()]
        if not "".join(parts[1:]).strip() and last is not None and a == last + len(insns[last]):
            insns[last] += bs  # GNU objdump continues a long instruction's bytes on the next line
        else:
            insns[a] = bs
            last = a
    return insns


def dump(exe, start, stop):
    """Address -> byte of .rodata, by objdump -s over [start, stop) (sections that are not loaded have addresses
    from 0 too, so only .rodata is asked for)."""
    out = {}
    for l in run([OBJDUMP, "-s", "-j", ".rodata", f"--start-address={start:#x}", f"--stop-address={stop:#x}", exe]).split("\n"):
        m = re.match(r"^ ([0-9a-f]+) ((?:[0-9a-f]{2,8} ?){1,4})", l)
        if m:
            a = int(m.group(1), 16)
            for j, b in enumerate(bytes.fromhex(m.group(2).replace(" ", ""))):
                out[a + j] = b
    return out


def main():
    check, exe, args = sys.argv[1], sys.argv[2], sys.argv[3:]
    r = subprocess.run([check, "-v", exe] + args, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"byte_check fails on {exe}:\n{r.stdout}{r.stderr}")
    syms = symbols(exe)
    files, insns, tables, words = [], [], [], []
    for l in r.stdout.split("\n"):
        m = re.match(r"^\s+(\S+:\d+): .* at 0x([0-9a-f]+) \[([0-9a-f ]+)\] \(data\)$", l)
        if m:
            words.append((m.group(1), int(m.group(2), 16), [int(x, 16) for x in m.group(3).split()]))
            continue
        m = re.match(r"^\s+(\S+:\d+): .* at 0x([0-9a-f]+) \[([0-9a-f ]+)\]: ", l)
        if m:
            insns.append((m.group(1), int(m.group(2), 16), [int(x, 16) for x in m.group(3).split()]))
            continue
        m = re.match(r"^(\S+\.asm): \S+ at 0x([0-9a-f]+) \((\S+)\): \d+ instructions, (\d+) bytes(?:, and its table, (\d+) bytes at 0x([0-9a-f]+))?", l)
        if m:
            files.append((m.group(1), int(m.group(2), 16), m.group(3), int(m.group(4))))
            if m.group(5):
                tables.append((m.group(1), int(m.group(6), 16), int(m.group(5))))
    bad = 0
    for path, a, name, n in files:
        if syms.get(name) != [a]:
            print(f"{path}: byte_check puts {name} at {a:#x}, {READELF} at {syms.get(name)}")
            bad += 1
    dis = {}
    for path, a, name, n in files:
        dis.update(disassembly(exe, a, a + n))
    for where, a, bs in insns:
        if dis.get(a) != bs:
            print(f"{where}: byte_check read {bs} at {a:#x}, {OBJDUMP} -d decodes {dis.get(a)} there")
            bad += 1
    shown = {}
    for path, a, n in tables:
        shown.update(dump(exe, a, a + n))
    for where, a, bs in words:
        got = [shown.get(a + j) for j in range(len(bs))]
        if got != bs:
            print(f"{where}: byte_check read {bs} at {a:#x}, {OBJDUMP} -s shows {got} there")
            bad += 1
    print(f"{exe}: {len(files)} symbols, {len(insns)} instructions, {len(tables)} tables ({len(words)} lines) read "
          f"alike by byte_check, {READELF} and {OBJDUMP}" if bad == 0 else f"{exe}: {bad} differences")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
