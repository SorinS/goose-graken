#!/bin/sh
# tools/bytecheck/fixtures.sh: writes the linked files GrakenTests/ByteCheck.lean and Tables.lean check,
# tests/bytecheck/*.elf. The first five each link the NASM files of tests/nasm/asmtext/twins, line, local and
# open, goose-goose's of tests/bytecheck/grid_cell and hash_rounds, and tests/bytecheck/start.asm, assembled by
# nasm (NASM=, default nasm) as elf64 with the note that the stack is not executable put before each file, the
# files of line/, grid_cell/ and hash_rounds/ with nasm's --prefix (line_, grid_cell_, hash_rounds_), as
# goose-lean's asm/link assembles goose-goose's files; then:
#   gnu.elf          GNU ld (GNU_LD=, default ld, else x86_64-elf-ld), an executable (ET_EXEC)
#   gnu-stripped.elf the same with -s: no symbol table, which the check refuses
#   lld-pie.elf      LLVM's lld (LLD=, default ld.lld), a position-independent executable (ET_DYN)
#   lld-so.elf       lld -shared -Bsymbolic, a shared object, as goose run's JIT library is linked
#   lld-textrel.elf  lld -pie -z notext with tests/bytecheck/textrel.asm too: DT_TEXTREL, which the check refuses
# and, from tests/nasm/asmtext/tables (two files that each have a table part, entry lo), GrakenTests/Tables.lean's:
#   tables-gnu.elf, tables-lld-pie.elf, tables-lld-so.elf
#                    each file its own object, linked as above
#   tables-one-object.elf
#                    the two files as one object (tests/bytecheck/tables-one-object.asm includes both), linked by
#                    GNU ld: nasm lays out its .rodata with one offset across both files, which the check refuses
#                    for hi.asm's table
# CI has neither nasm nor the linkers, so the files are checked in, as tests/nasm's nasm fixtures are; their
# versions go to tests/bytecheck/VERSIONS.
set -eu
cd "$(dirname "$0")/../.."
NASM=${NASM:-nasm}
if [ -z "${GNU_LD:-}" ]; then
    if ld --version 2>/dev/null | grep -q '^GNU ld'; then GNU_LD=ld; else GNU_LD=x86_64-elf-ld; fi
fi
LLD=${LLD:-ld.lld}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
asm() {
    out=$1; shift
    "$NASM" -f elf64 --before "section .note.GNU-stack noalloc noexec nowrite progbits" -o "$T/$out" "$@"
}
A=tests/nasm/asmtext
B=tests/bytecheck
for f in add3 qr_step sum4; do asm "twins_$f.o" "$A/twins/$f.asm"; asm "line_$f.o" --prefix line_ "$A/line/$f.asm"; done
asm count.o "$A/local/count.asm"
asm caller.o "$A/open/caller.asm"
asm grid_cell.o --prefix grid_cell_ "$B/grid_cell/grid_cell.asm"
asm grid_cell_at.o --prefix grid_cell_ "$B/grid_cell/grid_cell_at.asm"
asm hash_rounds.o --prefix hash_rounds_ "$B/hash_rounds/hash_rounds.asm"
asm start.o "$B/start.asm"
asm textrel.o "$B/textrel.asm"
objs="$T/start.o $T/twins_add3.o $T/twins_qr_step.o $T/twins_sum4.o $T/line_add3.o $T/line_qr_step.o $T/line_sum4.o $T/count.o $T/caller.o $T/grid_cell.o $T/grid_cell_at.o $T/hash_rounds.o"
"$GNU_LD" -o "$B/gnu.elf" $objs
"$GNU_LD" -s -o "$B/gnu-stripped.elf" $objs
"$LLD" -pie -o "$B/lld-pie.elf" $objs
"$LLD" -shared -Bsymbolic -o "$B/lld-so.elf" $objs
"$LLD" -pie -z notext -o "$B/lld-textrel.elf" $objs "$T/textrel.o"
asm lo.o "$A/tables/lo.asm"
asm hi.o "$A/tables/hi.asm"
asm lohi.o "$B/tables-one-object.asm"
"$GNU_LD" -e lo -o "$B/tables-gnu.elf" "$T/lo.o" "$T/hi.o"
"$LLD" -pie -e lo -o "$B/tables-lld-pie.elf" "$T/lo.o" "$T/hi.o"
"$LLD" -shared -Bsymbolic -o "$B/tables-lld-so.elf" "$T/lo.o" "$T/hi.o"
"$GNU_LD" -e lo -o "$B/tables-one-object.elf" "$T/lohi.o"
{
    echo "nasm: $("$NASM" -v)"
    echo "GNU ld: $("$GNU_LD" --version | head -1)"
    echo "lld: $("$LLD" --version | head -1)"
} > "$B/VERSIONS"
cat "$B/VERSIONS"
ls -l "$B"/*.elf
