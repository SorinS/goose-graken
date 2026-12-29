; Hand-written lines for the byte test: the rows of the allowed list's integer instructions that the
; decoder reads since the shift group, family by family. inc and dec at 8 bits (FE /0, /1) and at 16,
; 32 and 64 (FF /0, /1), of registers (ah and bh, and with REX dil, spl and r8 to r15) and of memory,
; RIP-relative (to L, before them) and absolute among them; nop, cld and std (90, FC, FD); not, neg,
; mul, imul, div and idiv of bytes (F6 /2 to /7), and imul and idiv of one operand at 16, 32 and 64 bits
; (F7 /5, /7); bt, bts, btr and btc at 16, 32 and 64 bits by a register (0F A3, AB, B3, BB) and by an
; immediate byte, 0 to 255 (0F BA /4 to /7), RIP-relative with the immediate after the displacement;
; shld and shrd at 16, 32 and 64 bits by an immediate byte and by cl (0F A4, A5, AC, AD); bsf (0F BC)
; beside tzcnt (F3 0F BC); xchg of bytes (86) and of a register with ax, eax or rax (90+r), and the
; forms nasm writes in the other order (divergent); push of a 4-byte number (68: nasm -O0 writes every
; push of a number so), pop of memory (8F /0), mov of an immediate byte to a byte register (B0+r), and
; call and jmp through a register or memory (FF /2, /4); the string moves and stores at each width,
; once and with rep (A4, A5, AA, AB); jrcxz (E3) by 0, backward, and by 127 and -128 bytes over 10-byte
; movs and nops.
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
group3:
    not al
    not ah
    not r8b
    not byte [rdi]
    not byte [rel L]
    neg bl
    neg spl
    neg byte [rsi+8]
    mul cl
    mul dil
    mul byte [rel L]
    imul dl
    imul bh
    imul r12b
    imul byte [rdi]
    div al
    div sil
    div r15b
    div byte [rdi+rcx]
    idiv al
    idiv ch
    idiv r9b
    idiv byte [rel L]
    imul ax
    imul r9w
    imul word [rdi]
    imul eax
    imul r10d
    imul dword [rel L]
    imul rax
    imul r11
    imul qword [rsp+8]
    idiv ax
    idiv r8w
    idiv word [rbx]
    idiv ecx
    idiv r13d
    idiv dword [rel L]
    idiv rcx
    idiv r14
    idiv qword [rdi+rsi*8]
bit_tests:
    bt ax, bx
    bt r9w, ax
    bt word [rdi], cx
    bt word [rel L], r10w
    bt ax, 15
    bt word [rsi+2], 200
    bt eax, ebx
    bt r12d, esi
    bt dword [rdi+rsi*4+8], eax
    bt dword [rel L], r11d
    bt eax, 31
    bt dword [rbx], 255
    bt rax, rbx
    bt r13, r14
    bt qword [rsp], rax
    bt qword [rel L], r8
    bt rax, 63
    bt qword [rel L], 128
    bts cx, dx
    bts word [rbp+8], si
    bts dx, 9
    bts ecx, edx
    bts dword [rel L], edi
    bts r8d, 0
    bts dword [rel L], 31
    bts rcx, rdx
    bts qword [r12], r15
    bts rdx, 64
    bts qword [rax+rbx*2], 200
    btr bx, si
    btr word [rel L], di
    btr si, 255
    btr ebx, esi
    btr dword [rdi], r9d
    btr r10d, 17
    btr dword [r13+0x100], 1
    btr rbx, rsi
    btr qword [rel L], rcx
    btr r11, 33
    btr qword [rdi], 7
    btc di, bp
    btc word [rbx], ax
    btc bp, 3
    btc edi, ebp
    btc dword [rsi+rdi], ecx
    btc esp, 100
    btc dword [rel L], 8
    btc rdi, rbp
    btc qword [rel L], r10
    btc r14, 62
    btc qword [rsp+16], 127
double_shifts:
    shld ax, bx, 1
    shld r8w, cx, 15
    shld word [rdi], dx, 31
    shld word [rel L], si, 200
    shld bx, ax, cl
    shld word [rbp+8], r9w, cl
    shld eax, ebx, 7
    shld r10d, r11d, 31
    shld dword [rdi+rsi*4+8], eax, 255
    shld dword [rel L], ecx, 1
    shld esp, ebp, cl
    shld dword [r13], r14d, cl
    shld rax, rbx, 63
    shld r12, r15, 32
    shld qword [rsp+8], rdx, 64
    shld qword [rel L], r8, 0
    shld rdi, rsi, cl
    shld qword [rel L], rax, cl
    shrd ax, bx, 1
    shrd r9w, dx, 16
    shrd word [rsi], cx, 17
    shrd word [rel L], di, cl
    shrd cx, ax, cl
    shrd eax, ebx, 7
    shrd r12d, r13d, 30
    shrd dword [rbx+rcx], esi, 128
    shrd dword [rel L], edx, cl
    shrd ebp, esp, cl
    shrd rax, rbx, 63
    shrd r14, r9, 1
    shrd qword [rdi], rcx, 100
    shrd qword [rel L], r11, 33
    shrd rdx, rax, cl
    shrd qword [abs 0x1000], r15, cl
bsf:
    bsf ax, bx
    bsf r9w, word [rdi]
    bsf cx, word [rel L]
    bsf eax, ebx
    bsf r10d, dword [rsi+rdi*2+4]
    bsf esp, dword [rel L]
    bsf rax, rbx
    bsf r15, qword [rsp]
    bsf rbp, qword [rel L]
    tzcnt eax, ebx
    tzcnt rax, qword [rdi]
xchg:
    xchg byte [rdi], al
    xchg al, byte [rdi]
    xchg byte [rel L], r9b
    xchg ah, byte [rsi]
    xchg spl, byte [rbx+8]
    xchg byte [r12+r13*2], dl
    xchg al, bl               ; divergent: nasm puts the first register in ModRM.reg, xchg bl, al
    xchg r10b, dil            ; divergent: nasm puts the first register in ModRM.reg, xchg dil, r10b
    xchg bx, ax
    xchg r8w, ax
    xchg ebx, eax
    xchg ecx, eax
    xchg r8d, eax
    xchg r15d, eax
    xchg rbx, rax
    xchg rsp, rax
    xchg r8, rax
    xchg r12, rax
    xchg eax, ebx             ; divergent: nasm writes 93, xchg ebx, eax (the register of the opcode first)
    xchg rax, r15             ; divergent: nasm writes 49 97, xchg r15, rax
    xchg eax, eax
push_pop_mov:
    push 0
    push 127
    push 128
    push -129
    push 0x7fffffff
    push -0x80000000
    pop qword [rdi]
    pop qword [rsp]
    pop qword [rsp+8]
    pop qword [rel L]
    pop qword [r12+r13*8]
    mov al, 0
    mov cl, 1
    mov ah, 0x7f
    mov bh, 0x80
    mov dil, 0xff
    mov spl, -1
    mov r8b, 200
    mov r15b, -128
call_jmp:
    call rax
    call r9
    call qword [rdi]
    call qword [rel L]
    call [rsp+8]
    call [abs 0x1000]
    jmp rbx
    jmp r15
    jmp qword [rdi+rsi*8]
    jmp qword [rel L]
    jmp [r13]
strings:
    movsb
    movsw
    movsd
    movsq
    rep movsb
    rep movsw
    rep movsd
    rep movsq
    stosb
    stosw
    stosd
    stosq
    rep stosb
    rep stosw
    rep stosd
    rep stosq
jrcxz_forms:
    jrcxz .next
.next:
    jrcxz jrcxz_forms
    jrcxz .edge
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    nop
    nop
    nop
    nop
    nop
    nop
    nop
.edge:
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    mov rax, 0x123456789abcdef0
    nop
    nop
    nop
    nop
    nop
    nop
    jrcxz .edge
