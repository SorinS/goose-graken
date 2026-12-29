; nasm-flags: -O0
; Hand-written programs for the byte test: branches, calls and local labels, RIP-relative and
; absolute operands, every addressing shape, immediates at the edges of their fields, and data
; words, in the forms Doppio's decoder reads.
bits 64
default rel
start:
    mov eax, [rel table]
    lea rcx, [table+8]
    mov rdx, [abs table]
    mov rsi, [rcx+table]
    call helper
    test eax, eax
    jz .zero
    jmp .done
.zero:
    xor eax, eax
.loop:
    dec ecx
    jne .loop
    jl start
.done:
    ret
helper:
    push rbx
    push 5
    push -1
    push qword [rsp+8]
    pop rbx
    pop qword [rsp]
    ret
addressing:
    mov rax, [rax]
    mov rax, [rbp]
    mov rax, [rsp]
    mov rax, [r12]
    mov rax, [r13]
    mov rax, [rax+127]
    mov rax, [rax+128]
    mov rax, [rax-128]
    mov rax, [rax-129]
    mov rax, [rax+rbx]
    mov rax, [rbx+rax*8+0x100]
    mov rax, [r12+r13*2]
    mov rax, [rbp+rbp]
    mov rax, [rsp+rax]
    mov rax, [nosplit rbx*4+8]
    mov rax, [nosplit rbx*1]
    mov rax, [nosplit rbx*2]
    mov rax, [abs 0x1000]
    lea ax, [rax+2]
    lea eax, [rax+rbx*2+4]
    lea rax, [rel helper]
    lea r11, [rdi*2+rdi]
    lea eax, [rdi*4]
    lea eax, [rdi*8+5]
    lea rax, [rdi*4-1]
    lea edx, [r13*8+0x7fffffff]
    lea r9, [r12*4-0x80000000]
    lea ax, [rbp*8+2]
    lea rcx, [nosplit rsi*2]
immediates:
    add rax, 127
    add rax, 128
    add rax, -128
    add rax, -129
    add rax, 0x7fffffff
    add rax, -0x80000000
    add eax, 0xffffffff
    add eax, -1
    add ax, 0xffff
    add ax, -32768
    add al, 255
    add al, -128
    add sil, 1
    add r8b, 2
    and r9w, 0x1234
    or ecx, 0x80
    adc rdx, rcx
    sbb al, [rdi]
    cmp byte [rdi], 0x80
    sub dword [rdi+4], 1000
    xor qword [rdi], -2
    test al, 0x80
    test eax, 0x80000000
    test qword [rdi], 7
    test [rdi], rax
    mov byte [rax], 0xff
    mov word [rax], 0xffff
    mov dword [rax], 0xffffffff
    mov qword [rax], -1
    mov eax, 0xffffffff
    mov r15d, 1
    mov rax, -1
    mov rax, 0x123456789
    mov r10, 1
    mov rax, strict qword 2
    mov rax, strict dword 3
    imul eax, ecx, 100
    imul rax, [rdi], -3
    imul ax, bx, 1000
    imul rax, rax, 3
    imul rbx, rcx
    imul ecx, [rsi]
shifts:
    shl rax, 1
    shl rax, cl
    shl eax, 31
    shr dx, 3
    sar qword [rdi], 1
    shr dword [rdi], cl
    sal r9, 2
unary:
    inc dword [rdi]
    dec rcx
    not r8
    neg word [rdi]
    mul rcx
    div dword [rsi]
    inc ax
moves:
    mov rax, rdx
    mov [rdi], esi
    mov cl, [rdi+1]
    movzx eax, byte [rdi]
    movzx eax, word [rdi]
    movzx rax, bl
    movzx ecx, ah
    movsxd rax, dword [rdi]
    movsxd r8, ecx
    movsx rbx, eax
    bswap eax
    bswap r12
    bsr rax, [rdi]
    bsr cx, dx
    xchg [rdi], rax
    xchg rax, [rdi]
    xchg rcx, [rdi]
conditions:
    sete al
    setne byte [rdi]
    seta cl
    setb dl
    setl bl
    setge sil
    seto r8b
    setp al
    cmove eax, ecx
    cmovne rax, [rdi]
    cmovb ax, bx
    cmovg r9, r10
    jo .t
    jno .t
    jb .t
    jae .t
    jbe .t
    ja .t
    js .t
    jns .t
    jp .t
    jnp .t
    jl .t
    jge .t
    jle .t
    jg .t
.t:
    prefetcht0 [rdi]
    prefetcht0 [rel table]
    call [rdi]
    jmp rax
    ret
table:
    dq 1, 2
    dd table - start
    dw 7
    db 0x80, -1
    dq start
