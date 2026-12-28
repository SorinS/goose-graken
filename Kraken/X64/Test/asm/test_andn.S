# Undefined flags: af, pf
# Test: andn (BMI1) complements its first source and ANDs the second, setting zf and sf and
# clearing cf and of, at 32 and 64 bits, from registers and memory
# Requires: bmi1

movq $81985529216486895, %rbx
movq $-81985529216486896, %rcx
andnq %rcx, %rbx, %rax
setz %r8b
sets %r9b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movzbl %r9b, %r9d
movzbl %r10b, %r10d
movzbl %r11b, %r11d
leaq (%r8,%r9,2), %r8
leaq (%r8,%r10,4), %r8
leaq (%r8,%r11,8), %r8
shlq $4, %r12
orq %r8, %r12
movq %rax, %r13
movq $-1, %rbx
movq $4660, %rcx
andnq %rcx, %rbx, %rax
setz %r8b
sets %r9b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movzbl %r9b, %r9d
movzbl %r10b, %r10d
movzbl %r11b, %r11d
leaq (%r8,%r9,2), %r8
leaq (%r8,%r10,4), %r8
leaq (%r8,%r11,8), %r8
shlq $4, %r12
orq %r8, %r12
movq %rax, %r14
movq $-9223372036854775808, %rbx
movq $-9223372036854775807, %rcx
andnq %rcx, %rbx, %rax
setz %r8b
sets %r9b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movzbl %r9b, %r9d
movzbl %r10b, %r10d
movzbl %r11b, %r11d
leaq (%r8,%r9,2), %r8
leaq (%r8,%r10,4), %r8
leaq (%r8,%r11,8), %r8
shlq $4, %r12
orq %r8, %r12
movq %rax, %r15
movl $4294901760, %ebx
movl $2147549183, %ecx
andnl %ecx, %ebx, %eax
setz %r8b
sets %r9b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movzbl %r9b, %r9d
movzbl %r10b, %r10d
movzbl %r11b, %r11d
leaq (%r8,%r9,2), %r8
leaq (%r8,%r10,4), %r8
leaq (%r8,%r11,8), %r8
shlq $4, %r12
orq %r8, %r12
movq %rax, %r13
movl $0, %ebx
movl $0, %ecx
andnl %ecx, %ebx, %eax

# Memory source
movq $0x00ff00ff00ff00ff, %rdx
pushq %rdx
movq $-1, %rsi
andnq (%rsp), %rsi, %rdi
popq %rdx
movl $0x0f0f0f0f, %ebx
andnl %ebx, %ebx, %ebp
