; Hand-written lines for the byte test: the rows of the allowed list's integer instructions that the
; decoder reads since the shift group, family by family. inc and dec at 8 bits (FE /0, /1) and at 16,
; 32 and 64 (FF /0, /1), of registers (ah and bh, and with REX dil, spl and r8 to r15) and of memory,
; RIP-relative (to L, before them) and absolute among them; nop, cld and std (90, FC, FD).
bits 64
default rel
L:
inc_dec:
    inc al
    inc ah
    inc bh
    inc dil
    inc spl
    inc r8b
    inc r15b
    inc byte [rdi]
    inc byte [rdi+rsi*4+8]
    inc byte [rel L]
    inc byte [r13]
    inc byte [rsp+8]
    inc byte [abs 0x1000]
    inc ax
    inc r10w
    inc word [rbx]
    inc word [rel L]
    inc eax
    inc r11d
    inc esp
    inc dword [nosplit rbx*4+8]
    inc dword [rel L]
    inc rax
    inc r15
    inc rbp
    inc qword [rsp+8]
    inc qword [rel L]
    dec al
    dec ch
    dec dh
    dec sil
    dec bpl
    dec r9b
    dec r14b
    dec byte [rdi]
    dec byte [r12+r13*8-128]
    dec byte [rel L]
    dec byte [rbp]
    dec byte [abs 0x1000]
    dec cx
    dec r13w
    dec word [rsi]
    dec word [rel L]
    dec ecx
    dec r12d
    dec ebp
    dec dword [rdi+0x12345678]
    dec dword [rel L]
    dec rcx
    dec r8
    dec rsp
    dec qword [rax+rcx*2]
    dec qword [rel L]
nop_cld_std:
    nop
    cld
    std
