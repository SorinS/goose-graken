# Undefined flags: af, pf
# Test: bzhi (BMI2) zeroes the bits from the index in the low byte of its second source up,
# with indexes past the width (cf set); zf and sf of the result, of cleared
# Requires: bmi2

movq $1311768467463790320, %rbx
movq $8, %rcx
bzhiq %rcx, %rbx, %rax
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
movq $1311768467463790320, %rbx
movq $0, %rcx
bzhiq %rcx, %rbx, %rax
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
movq $1311768467463790320, %rbx
movq $63, %rcx
bzhiq %rcx, %rbx, %rax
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
movq $1311768467463790320, %rbx
movq $64, %rcx
bzhiq %rcx, %rbx, %rax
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
movq $1311768467463790320, %rbx
movq $511, %rcx
bzhiq %rcx, %rbx, %rax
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
movl $4026531840, %ebx
movl $31, %ecx
bzhil %ecx, %ebx, %eax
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
movl $4026531840, %ebx
movl $32, %ecx
bzhil %ecx, %ebx, %eax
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
movl $4026531840, %ebx
movl $65311, %ecx
bzhil %ecx, %ebx, %eax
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
movl $2147483649, %ebx
movl $1, %ecx
bzhil %ecx, %ebx, %eax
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

# Memory source
movq $-1, %rdx
pushq %rdx
movq $40, %rsi
bzhiq %rsi, (%rsp), %rdi
popq %rdx
movl $16, %ebx
bzhil %ebx, %edx, %ebp
