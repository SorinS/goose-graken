# Test: sha1rnds4 with each round function, sha1nexte, sha1msg1 and sha1msg2, from registers and
# aligned memory
# Requires: sha_ni

# The stack should be dqword-aligned (so all m128 ops are OK)
subq $0x40, %rsp
movq $-7441392450524785546, %rax
movq %rax, 0(%rsp)
movq $7441392450524785545, %rax
movq %rax, 8(%rsp)
movq $-7946785942044036619, %rax
movq %rax, 16(%rsp)
movq $-3647565843674338593, %rax
movq %rax, 24(%rsp)
movq $1164115433906158532, %rax
movq %rax, 32(%rsp)
movq $2175216119781798972, %rax
movq %rax, 40(%rsp)
movq $-4409464645172800133, %rax
movq %rax, 48(%rsp)
movq $8711387064946514083, %rax
movq %rax, 56(%rsp)

movdqa 16(%rsp), %xmm15
# Four rounds with each round function and constant.
movdqa 0(%rsp), %xmm0
sha1rnds4 $0, %xmm15, %xmm0
movdqa 0(%rsp), %xmm1
sha1rnds4 $1, 32(%rsp), %xmm1
movdqa 0(%rsp), %xmm2
sha1rnds4 $2, %xmm15, %xmm2
movdqa 0(%rsp), %xmm3
sha1rnds4 $3, %xmm15, %xmm3
# Bits above the low two of the immediate are ignored.
movdqa 0(%rsp), %xmm4
sha1rnds4 $0xfe, %xmm15, %xmm4
movdqa 0(%rsp), %xmm5
sha1nexte %xmm15, %xmm5
movdqa 32(%rsp), %xmm6
sha1nexte 48(%rsp), %xmm6
movdqa 0(%rsp), %xmm7
sha1msg1 %xmm15, %xmm7
movdqa 32(%rsp), %xmm8
sha1msg1 48(%rsp), %xmm8
movdqa 0(%rsp), %xmm9
sha1msg2 %xmm15, %xmm9
movdqa 32(%rsp), %xmm10
sha1msg2 48(%rsp), %xmm10

addq $0x40, %rsp
