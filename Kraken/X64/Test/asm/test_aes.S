# Test: the AES instructions on FIPS 197's values: rounds of the cipher and of the inverse cipher,
# InvMixColumns and key generation, from registers and aligned memory; the legacy forms keep the
# bits above 128.
# Requires: aes

# The stack should be dqword-aligned (so all m128 ops are OK)
subq $0x80, %rsp
movq $3162358859602017561, %rax
movq %rax, 0(%rsp)
movq $597000630951593626, %rax
movq %rax, 8(%rsp)
movq $-5680072086526166368, %rax
movq %rax, 16(%rsp)
movq $393620946046001955, %rax
movq %rax, 24(%rsp)
movq $506097522914230528, %rax
movq %rax, 32(%rsp)
movq $1084818905618843912, %rax
movq %rax, 40(%rsp)
movq $3460026112562742377, %rax
movq %rax, 48(%rsp)
movq $6540832429114379736, %rax
movq %rax, 56(%rsp)
movq $-1, %rax
movq %rax, 64(%rsp)
movq $-1, %rax
movq %rax, 72(%rsp)
movq $-1, %rax
movq %rax, 80(%rsp)
movq $-1, %rax
movq %rax, 88(%rsp)

# All ones in ymm0; the legacy instructions keep its upper half.
vmovdqu 64(%rsp), %ymm0
# FIPS 197 appendix B: round 1 of the cipher, from the start of round 1 and the first round key.
movdqa 0(%rsp), %xmm0
aesenc 16(%rsp), %xmm0
movdqa 0(%rsp), %xmm1
movdqa 16(%rsp), %xmm2
aesenclast %xmm2, %xmm1
# The inverse cipher's rounds, on FIPS 197 appendix C.1's ciphertext.
movdqa 48(%rsp), %xmm3
aesdec %xmm2, %xmm3
movdqa 48(%rsp), %xmm4
aesdeclast 32(%rsp), %xmm4
aesimc %xmm2, %xmm5
aesimc 0(%rsp), %xmm6
# Key generation: SubWord and RotWord of dwords 1 and 3, with round constants.
aeskeygenassist $0x01, 32(%rsp), %xmm7
aeskeygenassist $0x36, %xmm2, %xmm8
aeskeygenassist $0x00, %xmm3, %xmm9
aeskeygenassist $0xff, %xmm0, %xmm10

addq $0x80, %rsp
