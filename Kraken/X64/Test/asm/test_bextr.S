# Undefined flags: af, sf, pf
# Test: bextr (BMI1) extracts the field its control register gives (start in the low byte,
# length in the next), with starts and lengths past the width; zf set, cf and of cleared
# Requires: bmi1

movq $1311768467463790320, %rbx
movq $2056, %rcx
bextrq %rcx, %rbx, %rax
setz %r8b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movl $0, %r9d
movzbl %r10b, %r10d
movzbl %r11b, %r11d
leaq (%r8,%r9,2), %r8
leaq (%r8,%r10,4), %r8
leaq (%r8,%r11,8), %r8
shlq $4, %r12
orq %r8, %r12
movq %rax, %r13
movq $1311768467463790320, %rbx
movq $8196, %rcx
bextrq %rcx, %rbx, %rax
setz %r8b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movl $0, %r9d
movzbl %r10b, %r10d
movzbl %r11b, %r11d
leaq (%r8,%r9,2), %r8
leaq (%r8,%r10,4), %r8
leaq (%r8,%r11,8), %r8
shlq $4, %r12
orq %r8, %r12
movq %rax, %r14
movq $1311768467463790320, %rbx
movq $65280, %rcx
bextrq %rcx, %rbx, %rax
setz %r8b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movl $0, %r9d
movzbl %r10b, %r10d
movzbl %r11b, %r11d
leaq (%r8,%r9,2), %r8
leaq (%r8,%r10,4), %r8
leaq (%r8,%r11,8), %r8
shlq $4, %r12
orq %r8, %r12
movq %rax, %r15
movq $1311768467463790320, %rbx
movq $2112, %rcx
bextrq %rcx, %rbx, %rax
setz %r8b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movl $0, %r9d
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
bextrq %rcx, %rbx, %rax
setz %r8b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movl $0, %r9d
movzbl %r10b, %r10d
movzbl %r11b, %r11d
leaq (%r8,%r9,2), %r8
leaq (%r8,%r10,4), %r8
leaq (%r8,%r11,8), %r8
shlq $4, %r12
orq %r8, %r12
movq %rax, %r14
movl $2309737967, %ebx
movl $4120, %ecx
bextrl %ecx, %ebx, %eax
setz %r8b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movl $0, %r9d
movzbl %r10b, %r10d
movzbl %r11b, %r11d
leaq (%r8,%r9,2), %r8
leaq (%r8,%r10,4), %r8
leaq (%r8,%r11,8), %r8
shlq $4, %r12
orq %r8, %r12
movq %rax, %r15
movl $2309737967, %ebx
movl $8224, %ecx
bextrl %ecx, %ebx, %eax
setz %r8b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movl $0, %r9d
movzbl %r10b, %r10d
movzbl %r11b, %r11d
leaq (%r8,%r9,2), %r8
leaq (%r8,%r10,4), %r8
leaq (%r8,%r11,8), %r8
shlq $4, %r12
orq %r8, %r12
movq %rax, %r13
movl $2309737967, %ebx
movl $1073807132, %ecx
bextrl %ecx, %ebx, %eax
setz %r8b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movl $0, %r9d
movzbl %r10b, %r10d
movzbl %r11b, %r11d
leaq (%r8,%r9,2), %r8
leaq (%r8,%r10,4), %r8
leaq (%r8,%r11,8), %r8
shlq $4, %r12
orq %r8, %r12
movq %rax, %r14
movq $-1, %rbx
movq $16777020, %rcx
bextrq %rcx, %rbx, %rax
setz %r8b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movl $0, %r9d
movzbl %r10b, %r10d
movzbl %r11b, %r11d
leaq (%r8,%r9,2), %r8
leaq (%r8,%r10,4), %r8
leaq (%r8,%r11,8), %r8
shlq $4, %r12
orq %r8, %r12
movq %rax, %r15

# Memory source
movq $0x0123456789abcdef, %rdx
pushq %rdx
movq $0x1c0c, %rsi
bextrq %rsi, (%rsp), %rdi
popq %rdx
movl $0x0404, %ebx
bextrl %ebx, %edx, %ebp
