# Test: adcx and adox (ADX) add with carry through cf and of alone, leaving the other flags
# as they are, at 32 and 64 bits, from registers and memory
# Requires: adx

# Set cf and of: 0x7fffffffffffffff + 0x8000000000000001 carries and does not overflow, so add more.
movq $-1, %rax
addq $1, %rax
movq $0x7fffffffffffffff, %rbx
movq $1, %rcx
addq %rcx, %rbx
# cf = 0, of = 1 now; two carry chains side by side.
movq $-1, %rax
movq $1, %rdx
adcxq %rdx, %rax
movq $-1, %rsi
movq $0, %rdi
adoxq %rdi, %rsi
movq $0x8000000000000000, %r8
adcxq %r8, %r8
movq $0x8000000000000000, %r9
adoxq %r9, %r9
movl $0xffffffff, %r10d
movq $-1, %r11
adcxl %r10d, %r11d
movl $0x80000000, %r12d
adoxl %r12d, %r12d
# From memory.
movq $0x8000000000000001, %rax
pushq %rax
movq $0x8000000000000000, %r13
adcxq (%rsp), %r13
movl $0x80000000, %r14d
adoxl (%rsp), %r14d
popq %rax
