#!/usr/bin/env python3
"""Regenerate the NASM fixtures of Graken's tests (tests/nasm) with nasm.

lake build checks the NASM code reader against these files; CI has no nasm, so they
are checked in, and this script remakes them where nasm is installed:

  tests/nasm/bytes/forms.asm      written by tools/nasm/Forms.lean (lake env lean):
                                  one line per form of the allowed list
  tests/nasm/bytes/<name>.tsv     for each tests/nasm/bytes/<name>.asm: the bytes
                                  nasm -f bin writes for each line, from its
                                  listing (line, offset, hex). The optimization
                                  is -O0 unless the file's first line says
                                  '; nasm-flags: ...'
  tests/nasm/reject/<name>.tsv    for each line of tests/nasm/reject/<name>.asm,
                                  assembled alone after 'bits 64' and
                                  'default rel' (and a label L): nasm's verdict
                                  (error, warning or ok) and first message
  tests/nasm/NASM-VERSION         nasm -v

Usage, from anywhere:  tools/nasm/fixtures.py   (NASM=path picks the nasm)
"""

import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
NASM = os.environ.get("NASM", "nasm")


def run(args, **kw):
    return subprocess.run(args, capture_output=True, text=True, **kw)


def listing_rows(lst):
    """(line, offset, hex) for each source line that emitted bytes, from a nasm listing."""
    rows = {}
    order = []
    for raw in lst.splitlines():
        m = re.match(r"^\s*(\d+)\s+([0-9A-F]{8})\s+(\S+)", raw)
        if not m or "*****" in raw:
            continue
        line, off, field = int(m.group(1)), int(m.group(2), 16), m.group(3)
        field = field.rstrip("-")
        rep = re.match(r"^([0-9A-F]+)<rep ([0-9A-F]+)h>$", field)
        if rep:
            hexs = rep.group(1).lower() * int(rep.group(2), 16)
        else:
            hexs = re.sub(r"[\[\]()]", "", field).lower()
            if not re.fullmatch(r"[0-9a-f]*", hexs):
                continue
        if line not in rows:
            rows[line] = [off, ""]
            order.append(line)
        rows[line][1] += hexs
    return [(line, rows[line][0], rows[line][1]) for line in order]


def flags_of(path):
    with open(path) as f:
        first = f.readline()
    m = re.match(r"^;\s*nasm-flags:\s*(.*)$", first.strip())
    return m.group(1).split() if m else ["-O0"]


def bytes_fixture(path):
    with tempfile.TemporaryDirectory() as tmp:
        lst = os.path.join(tmp, "out.lst")
        out = os.path.join(tmp, "out.bin")
        r = run([NASM] + flags_of(path) + ["-f", "bin", "-l", lst, "-o", out, path])
        if r.returncode != 0:
            sys.exit(f"{path}: nasm refused it:\n{r.stderr}")
        with open(lst) as f:
            rows = listing_rows(f.read())
    tsv = os.path.splitext(path)[0] + ".tsv"
    with open(tsv, "w") as f:
        f.write("line\toffset\tbytes\n")
        for line, off, hexs in rows:
            f.write(f"{line}\t{off}\t{hexs}\n")
    print(f"{os.path.relpath(tsv, ROOT)}: {len(rows)} lines with bytes")


def reject_fixture(path):
    cases = []
    with open(path) as f:
        for raw in f:
            line = raw.rstrip("\n")
            if line.strip() and not line.lstrip().startswith(";"):
                cases.append(line)
    out_rows = []
    with tempfile.TemporaryDirectory() as tmp:
        src = os.path.join(tmp, "case.asm")
        for case in cases:
            with open(src, "w") as f:
                f.write(f"bits 64\ndefault rel\n{case}\nL:\n")
            r = run([NASM, "-f", "bin", "-o", os.path.join(tmp, "case.bin"), src])
            msgs = [re.sub(r"^.*?case\.asm:\d+: ", "", m) for m in r.stderr.splitlines() if m.strip()]
            verdict = "error" if r.returncode != 0 else ("warning" if msgs else "ok")
            errors = [m for m in msgs if not m.startswith("warning:")]
            first = (errors or msgs or [""])[0]
            out_rows.append((case, verdict, first))
    tsv = os.path.splitext(path)[0] + ".tsv"
    with open(tsv, "w") as f:
        f.write("line\tnasm\tmessage\n")
        for case, verdict, msg in out_rows:
            f.write(f"{case}\t{verdict}\t{msg}\n")
    counts = {}
    for _, v, _ in out_rows:
        counts[v] = counts.get(v, 0) + 1
    print(f"{os.path.relpath(tsv, ROOT)}: {len(out_rows)} lines, nasm says {counts}")


def main():
    os.chdir(ROOT)
    r = run(["lake", "env", "lean", "tools/nasm/Forms.lean"])
    if r.returncode != 0:
        sys.exit(f"tools/nasm/Forms.lean failed:\n{r.stdout}{r.stderr}")
    version = run([NASM, "-v"]).stdout.strip()
    with open("tests/nasm/NASM-VERSION", "w") as f:
        f.write(version + "\n")
    print(version)
    for name in sorted(os.listdir("tests/nasm/bytes")):
        if name.endswith(".asm"):
            bytes_fixture(os.path.join("tests/nasm/bytes", name))
    for name in sorted(os.listdir("tests/nasm/reject")):
        if name.endswith(".asm"):
            reject_fixture(os.path.join("tests/nasm/reject", name))


if __name__ == "__main__":
    main()
