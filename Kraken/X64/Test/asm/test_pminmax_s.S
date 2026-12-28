# Test: the signed minima and maxima of bytes, words and doublewords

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
movq $130887239640359168, %rax
movq %rax, 48(%rsp)
movq $-107806011311095300, %rax
movq %rax, 56(%rsp)
movdqa 0(%rsp), %xmm8
movdqa 16(%rsp), %xmm9
movdqa 32(%rsp), %xmm10
movdqa 48(%rsp), %xmm11

movdqa %xmm8, %xmm0
pminsb %xmm9, %xmm0
movdqa %xmm10, %xmm1
pminsb 48(%rsp), %xmm1
movdqa %xmm8, %xmm2
pminsw %xmm9, %xmm2
movdqa %xmm10, %xmm3
pminsw 48(%rsp), %xmm3
movdqa %xmm8, %xmm4
pminsd %xmm9, %xmm4
movdqa %xmm10, %xmm5
pminsd 48(%rsp), %xmm5
movdqa %xmm8, %xmm6
pmaxsb %xmm9, %xmm6
movdqa %xmm10, %xmm7
pmaxsb 48(%rsp), %xmm7

# The last two, into fresh registers
movdqa %xmm8, %xmm14
pmaxsw %xmm9, %xmm14
movdqa %xmm8, %xmm15
pmaxsd 48(%rsp), %xmm15

addq $0x40, %rsp
