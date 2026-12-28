; Lines nasm assembles, with or without a warning, that the reader refuses: their meaning in
; Kraken's syntax would be a guess, or Kraken has no such instruction.
inc [rax]
add [rax], 1
mov [rax], 1
push [rax]
pop [rax]
bt [rax], 3
test [rax], 1
neg [rax]
shl [rax], 1
add rax, 0x80000000
and rax, 0xffffffff
add eax, 0x100000000
add al, 256
add al, -129
shl rax, 256
pshufd xmm0, xmm1, 256
mov qword [rax], 0x80000000
mov rax, [rel 0]
mov rax, [0]
lea rax, [rel L+rbx]
lea rax, [rax+rsp]
lea rax, [rsp*1]
lea rax, [rbx*3]
movzx rax, eax
bswap ax
sete eax
ret 8
movsd xmm0, xmm1
pextrb rax, xmm0, 1
pcmpestri xmm0, xmm1, 0
lock add [rax], eax
syscall
mov eax, $0f
mov rax, 18446744073709551616
jmp L+8
mov rax, $
times 2 nop
x equ 3
repe movsb
inc rax, rbx
mov ax, ds
mov rax, cr0
mov rax, r16
mov rax, k1
