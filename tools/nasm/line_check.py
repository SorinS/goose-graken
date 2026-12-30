#!/usr/bin/env python3
"""Check that nasm and goose-asm write the same bytes for a NASM file with %line lines as for the
same file without them.

goose-goose is to write '%line N+0 file.goose' before the instructions of each Goose line, so that the
debug information nasm and goose-asm write points at the Goose source. The NASM code reader takes these
lines as empty ones (GrakenTests/Nasm/Line.lean): the program it reads is the file's without them.
This checks the assemblers' side, on which a check of the bytes against the proved program relies.
For each file of tests/nasm/line and tests/nasm/asmtext/line, the file without its %line lines (each
line that begins with %line after blanks), written under the same name in another directory (an
object holds its source's name), must assemble to the same bytes, in each of -f bin, -f elf64 and
-f win64 that the assembler takes the file in. And nasm must take the directives: with -g -F dwarf
its two objects have the same .text and .rodata, and only the one with %line lines names the files
they give.

nasm (NASM=path; tests/nasm/NASM-VERSION is the one that wrote the fixtures) and goose-asm
(GOOSE_ASM=path; empty to leave it out) are needed, so CI does not run this.

Usage, from anywhere:  tools/nasm/line_check.py
"""

import glob
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
NASM = os.environ.get("NASM", "nasm")
GOOSE_ASM = os.environ.get("GOOSE_ASM", "goose-asm")
FORMATS = ["bin", "elf64", "win64"]

LINE = re.compile(r"[ \t]*%line\b", re.I)
ARGS = re.compile(r"[ \t]*%line[ \t]+\d+(?:\+\d+)?(?:[ \t]+(.*))?$", re.I)


def file_name(line):
    """The file name of a %line line as the fixtures write it: quoted, or the rest of the line
    before its comment, its words joined by one blank."""
    rest = (ARGS.match(line).group(1) or "").strip()
    if rest[:1] in ("'", '"'):
        return rest[1:rest.index(rest[0], 1)]
    return " ".join(rest.split(";")[0].split()) or None


def sections(path):
    """The sections of an ELF64 little-endian object, by name."""
    with open(path, "rb") as f:
        d = f.read()

    def num(b, off, n):
        return int.from_bytes(b[off:off + n], "little")

    shoff, shentsize, shnum, shstrndx = num(d, 0x28, 8), num(d, 0x3A, 2), num(d, 0x3C, 2), num(d, 0x3E, 2)
    hdrs = [d[shoff + i * shentsize:shoff + (i + 1) * shentsize] for i in range(shnum)]
    names = num(hdrs[shstrndx], 0x18, 8)
    out = {}
    for h in hdrs:
        start = names + num(h, 0, 4)
        name = d[start:d.index(b"\0", start)].decode()
        off, size, kind = num(h, 0x18, 8), num(h, 0x20, 8), num(h, 4, 4)
        out[name] = b"" if kind == 8 else d[off:off + size]  # SHT_NOBITS has no bytes
    return out


def assemble(tool, args, cwd):
    r = subprocess.run([tool] + args, cwd=cwd, capture_output=True, text=True)
    return r.returncode == 0, (r.stdout + r.stderr).strip()


def main():
    os.chdir(ROOT)
    tools = [("nasm", NASM)] + ([("goose-asm", GOOSE_ASM)] if GOOSE_ASM else [])
    for name, tool in tools:
        ok, out = assemble(tool, ["-v"], ROOT)
        if not ok:
            sys.exit(f"{name} ({tool}) does not run: {out}")
        print(f"{name}: {out.splitlines()[0]}")
    files = sorted(glob.glob("tests/nasm/line/*.asm")) + sorted(glob.glob("tests/nasm/asmtext/line/*.asm"))
    failures, same, refused = [], 0, 0
    for path in files:
        with open(path) as f:
            lines = f.read().split("\n")
        kept = [l for l in lines if not LINE.match(l)]
        names = sorted({n for n in (file_name(l) for l in lines if LINE.match(l)) if n})
        if len(kept) == len(lines):
            failures.append(f"{path}: no %line line")
            continue
        base = os.path.basename(path)
        with tempfile.TemporaryDirectory() as tmp:
            a, b = os.path.join(tmp, "with"), os.path.join(tmp, "without")
            os.mkdir(a)
            os.mkdir(b)
            with open(os.path.join(a, base), "w") as f:
                f.write("\n".join(lines))
            with open(os.path.join(b, base), "w") as f:
                f.write("\n".join(kept))
            report = []
            for name, tool in tools:
                for fmt in FORMATS:
                    ok_b, _ = assemble(tool, ["-f", fmt, "-o", "out", base], b)
                    ok_a, msg_a = assemble(tool, ["-f", fmt, "-o", "out", base], a)
                    if not ok_b and not ok_a:
                        refused += 1
                        report.append(f"{name} {fmt}: refused, with and without")
                        continue
                    if ok_a != ok_b:
                        failures.append(f"{path}: {name} -f {fmt} takes it only {'with' if ok_a else 'without'} its %line lines: {msg_a}")
                        continue
                    with open(os.path.join(a, "out"), "rb") as fa, open(os.path.join(b, "out"), "rb") as fb:
                        if fa.read() != fb.read():
                            failures.append(f"{path}: {name} -f {fmt} writes other bytes with its %line lines")
                            continue
                    same += 1
                    report.append(f"{name} {fmt}: same")
            # nasm takes the directives: the debug information differs, the code and data do not
            for d in (a, b):
                ok, out = assemble(NASM, ["-f", "elf64", "-g", "-F", "dwarf", "-o", "g.o", base], d)
                if not ok:
                    failures.append(f"{path}: nasm -g -F dwarf refuses it: {out}")
                    break
            else:
                sa, sb = sections(os.path.join(a, "g.o")), sections(os.path.join(b, "g.o"))
                for s in (".text", ".rodata"):
                    if sa.get(s) != sb.get(s):
                        failures.append(f"{path}: nasm -g writes another {s} with its %line lines")
                with open(os.path.join(a, "g.o"), "rb") as f:
                    ga = f.read()
                with open(os.path.join(b, "g.o"), "rb") as f:
                    gb = f.read()
                for n in names:
                    if n.encode() not in ga or n.encode() in gb:
                        failures.append(f"{path}: nasm -g's object does not name {n!r} with the %line lines only")
                report.append(f"nasm -g: same .text and .rodata; the debug information names {len(names)} file(s)")
        print(f"{path}: {len(lines) - len(kept)} %line lines; " + "; ".join(report))
    print(f"{same} assemblies the same with and without the %line lines, {refused} refused both ways, "
          f"{len(failures)} failures")
    for f in failures:
        print("FAIL " + f)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
