# Undefined flags: af, pf
# Test: blsi, blsmsk and blsr (BMI1): the lowest set bit isolated, masked up to, or cleared, and
# their flags (cf from whether the source is zero), at 32 and 64 bits, from registers and memory
# Requires: bmi1

movq $81985529216486656, %rbx
blsiq %rbx, %rax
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
xorq %rax, %r13
movq $-9223372036854775808, %rbx
blsiq %rbx, %rax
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
xorq %rax, %r14
movq $0, %rbx
blsiq %rbx, %rax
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
xorq %rax, %r15
movq $1, %rbx
blsiq %rbx, %rax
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
xorq %rax, %r13
movq $-1, %rbx
blsiq %rbx, %rax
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
xorq %rax, %r14
movl $0x80000000, %ebx
blsil %ebx, %eax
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
xorq %rax, %r15
movl $0, %ebx
blsil %ebx, %eax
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
shlq $4, %rbp
orq %r8, %rbp
xorq %rax, %r14
movq $81985529216486656, %rbx
blsmskq %rbx, %rax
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
xorq %rax, %r15
movq $-9223372036854775808, %rbx
blsmskq %rbx, %rax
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
xorq %rax, %r13
movq $0, %rbx
blsmskq %rbx, %rax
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
xorq %rax, %r14
movq $1, %rbx
blsmskq %rbx, %rax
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
xorq %rax, %r15
movq $-1, %rbx
blsmskq %rbx, %rax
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
xorq %rax, %r13
movl $0x80000000, %ebx
blsmskl %ebx, %eax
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
xorq %rax, %r15
movl $0, %ebx
blsmskl %ebx, %eax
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
shlq $4, %rbp
orq %r8, %rbp
xorq %rax, %r14
movq $81985529216486656, %rbx
blsrq %rbx, %rax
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
xorq %rax, %r14
movq $-9223372036854775808, %rbx
blsrq %rbx, %rax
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
xorq %rax, %r15
movq $0, %rbx
blsrq %rbx, %rax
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
xorq %rax, %r13
movq $1, %rbx
blsrq %rbx, %rax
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
xorq %rax, %r14
movq $-1, %rbx
blsrq %rbx, %rax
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
xorq %rax, %r15
movl $0x80000000, %ebx
blsrl %ebx, %eax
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
xorq %rax, %r15
movl $0, %ebx
blsrl %ebx, %eax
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
shlq $4, %rbp
orq %r8, %rbp
xorq %rax, %r14

# Memory source
movq $0x0000ff0000000000, %rdx
pushq %rdx
blsiq (%rsp), %rdi
blsmskq (%rsp), %rsi
popq %rdx
movl $0x30, %ecx
blsrl %ecx, %edx
