; Lines nasm refuses, each assembled alone after 'bits 64' and 'default rel' (tools/nasm/fixtures.py
; records nasm's message). The reader must refuse every one.
movzx eax, [rax]
movsx rax, [rax]
lea rax, [rip+8]
mov rax, qword ptr [rax]
jcxz L
loopw L
push dword 1
push eax
pop eax
xchg [rax], [rbx]
mov [rax], [rbx]
lea rax, rbx
adcx rax, ebx
mulx eax, ebx, rcx
lea rax, [rax+rsp*2]
lea rax, [rsp*2]
lea rax, [rax*16]
mov rax, [rax+rbx+rcx]
mov ax, [eax+rbx]
mov al, [bx]
mov sil, ah
mov r8b, ah
movzx rax, ah
shl rax
add rax
cmp 1, rax
mov eax, 12h3
mov eax, 0b2
mov eax, 9q
mov eax, 1e3
bt al, 3
vpand zmm0, zmm1, zmm2
paddd [rax], xmm0
movdqa xmm16, xmm1
lea rax, [rax-rbx]
call short L
jmp dword [rax]
vmovdqu zmm0, [rax]
lea rax, [rel far]
