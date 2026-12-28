; sum4: sum4.s in NASM syntax
bits 64
default rel
section .text
global sum4:function
sum4:
    xor eax, eax
    mov ecx, 4
    lea rdx, [sum4__tbl]
sum4__loop:
    add rax, [rdx]
    add rdx, 8
    dec ecx
    jne sum4__loop
    call helper
    ret
global helper:function
helper:
    mov rcx, 0x123456789
    imul rax, rax, 3
    mov rdx, [rsp+rcx*8-8]
    cmovne rax, rdx
    ret
section .rodata
align 8, db 0
sum4__tbl:
    dq 1
    dq 2
    dd 3
    dd 4
    dw 5
    db 6
align 8, db 0
static tab:data
tab:
    dq -1
