; hi: the second file. Its table part opens with 'align 8' and holds an
; 'align 16'. nasm lays it out from its own object's offset 0, where 'align 8'
; adds nothing and 'align 16' adds 7 bytes: hi__x is 16 bytes after hi__tbl,
; and [rdx+16] reads it. Laid out with one offset after lo.asm's 5 bytes, as
; one object would be, 'align 8' would add 3 bytes and 'align 16' 15: hi__x
; would be 24 bytes after hi__tbl, and [rdx+16] would read padding.
bits 64
default rel
section .text
global hi:function
hi:
    lea rdx, [hi__tbl]
    mov rax, [rdx]
    add rax, [rdx+16]
    add rax, [hi__x]
    ret
section .rodata
align 8, db 0
hi__tbl:
    dq 5
    db 6
align 16, db 0
hi__x:
    dq 7
    dq 8
