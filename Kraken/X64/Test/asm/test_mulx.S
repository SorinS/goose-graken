# Test: mulx (BMI2) multiplies rdx by its source without touching the flags, the low half to its
# second operand and the high half to its third, at 32 and 64 bits
# Requires: bmi2

# The flags stay as the last addq leaves them.
movq $-1, %rax
addq $1, %rax
movq $0xfedcba9876543210, %rdx
movq $0x0123456789abcdef, %rbx
mulxq %rbx, %rsi, %rdi
movq $-1, %rdx
movq $-1, %rcx
mulxq %rcx, %r8, %r9
# The same register for both halves: the high half is written last.
movq $0x100000000, %rdx
movq $0x300000005, %r10
mulxq %r10, %r11, %r11
movl $0xffffffff, %edx
movl $0xfffffffe, %ecx
mulxl %ecx, %r12d, %r13d
# From memory.
movq $0x8000000000000003, %rax
pushq %rax
movq $0x10, %rdx
mulxq (%rsp), %r14, %r15
mulxl (%rsp), %ebx, %ebp
popq %rax
