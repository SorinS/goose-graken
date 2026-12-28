# Test: pclmulqdq multiplies the quadwords its immediate picks, carry-less, and keeps the bits above 128
# The operands are those of Intel's white paper on carry-less multiplication (Gueron and Kounavis).
# Requires: pclmulqdq

# The stack should be dqword-aligned (so all m128 ops are OK)
subq $0x40, %rsp
movq $0x63746f725d53475d, %rax
movq %rax, 0(%rsp)
movq $0x7b5b546573745665, %rax
movq %rax, 8(%rsp)
movq $0x5b477565726f6e5d, %rax
movq %rax, 16(%rsp)
movq $0x4869285368617929, %rax
movq %rax, 24(%rsp)
movq $-1, %rax
movq %rax, 32(%rsp)
movq %rax, 40(%rsp)
movq %rax, 48(%rsp)
movq %rax, 56(%rsp)

movdqa 16(%rsp), %xmm1
# All ones in ymm2; the legacy instructions keep its upper half.
vmovdqu 32(%rsp), %ymm2
movdqa 0(%rsp), %xmm2
pclmulqdq $0x00, %xmm1, %xmm2
movdqa 0(%rsp), %xmm3
pclmulqdq $0x01, %xmm1, %xmm3
movdqa 0(%rsp), %xmm4
pclmulqdq $0x10, %xmm1, %xmm4
movdqa 0(%rsp), %xmm5
pclmulqdq $0x11, 16(%rsp), %xmm5
# Bits other than 0 and 4 of the immediate are ignored: the square of the high quadword.
movdqa 0(%rsp), %xmm6
pclmulqdq $0xee, %xmm6, %xmm6

addq $0x40, %rsp
