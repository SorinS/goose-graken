; sum4: sum4.s in NASM syntax, with %line lines among its lines
bits 64
default rel
section .text
global sum4:function
sum4:
%line 10+0 sum4.goose
    xor eax, eax
    mov ecx, 4
    lea rdx, [sum4__tbl]
sum4__loop:
%line 11+0 sum4.goose
%line 11+0 sum4.goose
    add rax, [rdx]
    add rdx, 8
    dec ecx
    jne sum4__loop
%line 12
    call helper
    ret
global helper:function
helper:
%line 20+1 'sum4.goose' ; one line each
    mov rcx, 0x123456789
    imul rax, rax, 3
    mov rdx, [rsp+rcx*8-8]
    cmovne rax, rdx
    ret
section .rodata
align 8, db 0
%line 30+0 sum4.goose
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
%line 31+0 sum4.goose
    dq -1
%line 32+0 sum4.goose
