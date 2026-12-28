# Test: pcmpeqb, pcmpeqw, pcmpeqd and pcmpeqq set the lanes that are equal to all ones

# The stack should be dqword-aligned (so all m128 ops are OK)
subq $0x40, %rsp
movq $-9151172371732791041, %rax
movq %rax, 0(%rsp)
movq $-7854278847465610881, %rax
movq %rax, 8(%rsp)
movq $-9151175670267674369, %rax
movq %rax, 16(%rsp)
movq $-7854558127714033281, %rax
movq %rax, 24(%rsp)
movq $-1075915013806194880, %rax
movq %rax, 32(%rsp)
movq $9169426154329604479, %rax
movq %rax, 40(%rsp)
movq $-9151172371732791041, %rax
movq %rax, 48(%rsp)
movq $-7854278847465610881, %rax
movq %rax, 56(%rsp)
movdqa 0(%rsp), %xmm8
movdqa 16(%rsp), %xmm9
movdqa 32(%rsp), %xmm10
movdqa 48(%rsp), %xmm11

movdqa %xmm8, %xmm0
pcmpeqb %xmm9, %xmm0
movdqa %xmm10, %xmm1
pcmpeqb 48(%rsp), %xmm1
movdqa %xmm8, %xmm2
pcmpeqw %xmm9, %xmm2
movdqa %xmm10, %xmm3
pcmpeqw 48(%rsp), %xmm3
movdqa %xmm8, %xmm4
pcmpeqd %xmm9, %xmm4
movdqa %xmm10, %xmm5
pcmpeqd 48(%rsp), %xmm5
movdqa %xmm8, %xmm6
pcmpeqq %xmm9, %xmm6
movdqa %xmm10, %xmm7
pcmpeqq 48(%rsp), %xmm7

addq $0x40, %rsp
