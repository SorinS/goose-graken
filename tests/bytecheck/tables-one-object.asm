; tests/nasm/asmtext/tables' two files as one file, so one object: nasm lays out
; its .rodata with one offset across both files' tables, as asm_text lays out
; the tables of a set. Not one of the checked files: GrakenTests/Tables.lean
; checks this object, linked, against the two files' MANIFEST, and requires the
; byte check to fail at hi.asm's table, which this layout moves.
%include "tests/nasm/asmtext/tables/lo.asm"
%include "tests/nasm/asmtext/tables/hi.asm"
