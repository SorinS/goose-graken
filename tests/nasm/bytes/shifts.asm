; Hand-written lines for the byte test: the shift and rotate group (group 2 of the opcode map, the rows
; C0, C1, D0, D1, D2 and D3). Each of its operations (rol, ror, rcl, rcr, shl, shr, sar, and sal, which is
; shl) at 8, 16, 32 and 64 bits: by an immediate other than 1 (C0, C1; nasm writes the count 1 in the
; rows D0, D1), by 1 and by cl; of registers (ah and bh, and with REX dil, spl and r8 to r15) and of
; memory, RIP-relative with the immediate after the displacement among them.
bits 64
default rel
rol_forms:
    rol al, 3
    rol ah, 7
    rol dil, 200
    rol r9b, 1
    rol spl, cl
    rol bh, cl
    rol byte [rdi+rsi*4+8], 2
    rol byte [rel L], 1
    rol byte [rel L], 4
    rol byte [r13], cl
    rol ax, 15
    rol r10w, 1
    rol di, cl
    rol word [rbx], 31
    rol word [rel L], cl
    rol eax, 16
    rol r11d, 1
    rol esp, cl
    rol dword [nosplit rbx*4+8], 255
    rol dword [rel L], 1
    rol rax, 63
    rol r15, 1
    rol rbp, cl
    rol qword [rsp+8], 32
    rol qword [abs 0x1000], cl
ror_forms:
    ror al, 3
    ror ah, 7
    ror dil, 200
    ror r9b, 1
    ror spl, cl
    ror bh, cl
    ror byte [rdi+rsi*4+8], 2
    ror byte [rel L], 1
    ror byte [rel L], 4
    ror byte [r13], cl
    ror ax, 15
    ror r10w, 1
    ror di, cl
    ror word [rbx], 31
    ror word [rel L], cl
    ror eax, 16
    ror r11d, 1
    ror esp, cl
    ror dword [nosplit rbx*4+8], 255
    ror dword [rel L], 1
    ror rax, 63
    ror r15, 1
    ror rbp, cl
    ror qword [rsp+8], 32
    ror qword [abs 0x1000], cl
rcl_forms:
    rcl al, 3
    rcl ah, 7
    rcl dil, 200
    rcl r9b, 1
    rcl spl, cl
    rcl bh, cl
    rcl byte [rdi+rsi*4+8], 2
    rcl byte [rel L], 1
    rcl byte [rel L], 4
    rcl byte [r13], cl
    rcl ax, 15
    rcl r10w, 1
    rcl di, cl
    rcl word [rbx], 31
    rcl word [rel L], cl
    rcl eax, 16
    rcl r11d, 1
    rcl esp, cl
    rcl dword [nosplit rbx*4+8], 255
    rcl dword [rel L], 1
    rcl rax, 63
    rcl r15, 1
    rcl rbp, cl
    rcl qword [rsp+8], 32
    rcl qword [abs 0x1000], cl
rcr_forms:
    rcr al, 3
    rcr ah, 7
    rcr dil, 200
    rcr r9b, 1
    rcr spl, cl
    rcr bh, cl
    rcr byte [rdi+rsi*4+8], 2
    rcr byte [rel L], 1
    rcr byte [rel L], 4
    rcr byte [r13], cl
    rcr ax, 15
    rcr r10w, 1
    rcr di, cl
    rcr word [rbx], 31
    rcr word [rel L], cl
    rcr eax, 16
    rcr r11d, 1
    rcr esp, cl
    rcr dword [nosplit rbx*4+8], 255
    rcr dword [rel L], 1
    rcr rax, 63
    rcr r15, 1
    rcr rbp, cl
    rcr qword [rsp+8], 32
    rcr qword [abs 0x1000], cl
shl_forms:
    shl al, 3
    shl ah, 7
    shl dil, 200
    shl r9b, 1
    shl spl, cl
    shl bh, cl
    shl byte [rdi+rsi*4+8], 2
    shl byte [rel L], 1
    shl byte [rel L], 4
    shl byte [r13], cl
    shl ax, 15
    shl r10w, 1
    shl di, cl
    shl word [rbx], 31
    shl word [rel L], cl
    shl eax, 16
    shl r11d, 1
    shl esp, cl
    shl dword [nosplit rbx*4+8], 255
    shl dword [rel L], 1
    shl rax, 63
    shl r15, 1
    shl rbp, cl
    shl qword [rsp+8], 32
    shl qword [abs 0x1000], cl
shr_forms:
    shr al, 3
    shr ah, 7
    shr dil, 200
    shr r9b, 1
    shr spl, cl
    shr bh, cl
    shr byte [rdi+rsi*4+8], 2
    shr byte [rel L], 1
    shr byte [rel L], 4
    shr byte [r13], cl
    shr ax, 15
    shr r10w, 1
    shr di, cl
    shr word [rbx], 31
    shr word [rel L], cl
    shr eax, 16
    shr r11d, 1
    shr esp, cl
    shr dword [nosplit rbx*4+8], 255
    shr dword [rel L], 1
    shr rax, 63
    shr r15, 1
    shr rbp, cl
    shr qword [rsp+8], 32
    shr qword [abs 0x1000], cl
sar_forms:
    sar al, 3
    sar ah, 7
    sar dil, 200
    sar r9b, 1
    sar spl, cl
    sar bh, cl
    sar byte [rdi+rsi*4+8], 2
    sar byte [rel L], 1
    sar byte [rel L], 4
    sar byte [r13], cl
    sar ax, 15
    sar r10w, 1
    sar di, cl
    sar word [rbx], 31
    sar word [rel L], cl
    sar eax, 16
    sar r11d, 1
    sar esp, cl
    sar dword [nosplit rbx*4+8], 255
    sar dword [rel L], 1
    sar rax, 63
    sar r15, 1
    sar rbp, cl
    sar qword [rsp+8], 32
    sar qword [abs 0x1000], cl
sal_forms:
    sal bl, 3
    sal r12w, 1
    sal dword [rdi], cl
    sal rax, 9
L:
