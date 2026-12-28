# Test: pdep and pext (BMI2) deposit and extract the bits at the set bits of a mask, at 32
# and 64 bits, from registers and memory; the flags are unchanged
# Requires: bmi2

# The flags stay as the last addq leaves them.
movq $-1, %rax
addq $1, %rax
movq $81985529216486895, %rbx
movq $-1085102592571150096, %rcx
pdepq %rcx, %rbx, %r8
pextq %rcx, %rbx, %rax
pextq %rcx, %rbx, %r13
movq $255, %rbx
movq $-9223372036854775807, %rcx
pdepq %rcx, %rbx, %r9
pextq %rcx, %rbx, %rax
pextq %rcx, %rbx, %r14
movq $-1, %rbx
movq $6148914691236517205, %rcx
pdepq %rcx, %rbx, %r10
pextq %rcx, %rbx, %rax
pextq %rcx, %rbx, %r15
movq $4660, %rbx
movq $0, %rcx
pdepq %rcx, %rbx, %r11
pextq %rcx, %rbx, %rax
pextq %rcx, %rbx, %r13
movq $-2401053089206453570, %rbx
movq $-1, %rcx
pdepq %rcx, %rbx, %r12
pextq %rcx, %rbx, %rax
pextq %rcx, %rbx, %r14
movl $0x00ff00ff, %ebx
movl $0xf0f0f0f0, %ecx
pdepl %ecx, %ebx, %esi
pextl %ecx, %ebx, %edx

# Memory mask
movq $0x0f0f0f0f0f0f0f0f, %rax
pushq %rax
pdepq (%rsp), %rbx, %rbp
pextl (%rsp), %ecx, %eax
popq %rcx
