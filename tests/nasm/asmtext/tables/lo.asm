; lo: the first of two files that each have a table part. nasm lays out each
; file's .rodata in its own object, from the object's offset 0, and the linker
; places each object's section at a multiple of its alignment.
bits 64
default rel
section .text
global lo:function
lo:
    movzx eax, word [lo__tbl]
    movzx ecx, byte [lo__b]
    add eax, ecx
    ret
section .rodata
lo__tbl:
    dw 0x1234
align 4, db 0
lo__b:
    db 0x56
