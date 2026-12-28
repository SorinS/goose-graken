# Test: psraw and psrad shift each lane right with its sign, a count of the lane's width or more
# filling it with the sign; counts from an immediate, an xmm register and memory (its low quadword)

# The stack should be dqword-aligned (so all m128 ops are OK)
subq $0x40, %rsp
movq $-9151172371732791041, %rax
movq %rax, 0(%rsp)
movq $-7854278847465610881, %rax
movq %rax, 8(%rsp)
movq $32782495892046079, %rax
movq %rax, 16(%rsp)
movq $-107784807068068686, %rax
movq %rax, 24(%rsp)
movq $-1075915013806194880, %rax
movq %rax, 32(%rsp)
movq $9169426154329604479, %rax
movq %rax, 40(%rsp)
movq $5, %rax
movq %rax, 48(%rsp)
movq $68719476736, %rax
movq %rax, 56(%rsp)
movdqa 0(%rsp), %xmm8
movdqa 16(%rsp), %xmm9
movdqa 32(%rsp), %xmm10
movdqa 48(%rsp), %xmm11

movq $5, %rax
movq %rax, %xmm7
movq $33, %rax
movq %rax, %xmm6
movdqa %xmm8, %xmm0
psraw $3, %xmm0
movdqa %xmm8, %xmm1
psraw $16, %xmm1
movdqa %xmm8, %xmm2
psrad $31, %xmm2
movdqa %xmm8, %xmm3
psrad $200, %xmm3
movdqa %xmm9, %xmm4
psraw %xmm7, %xmm4
movdqa %xmm9, %xmm5
psrad %xmm6, %xmm5
movdqa %xmm10, %xmm12
psraw 48(%rsp), %xmm12

addq $0x40, %rsp
