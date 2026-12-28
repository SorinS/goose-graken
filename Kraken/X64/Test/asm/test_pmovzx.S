# Test: pmovzx widens the low lanes of an xmm register or of memory (unaligned, as many bytes as
# it uses), zero-extending them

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

pmovzxbw %xmm8, %xmm0
pmovzxbw 24(%rsp), %xmm1
pmovzxbd %xmm8, %xmm2
pmovzxbd 20(%rsp), %xmm3
pmovzxbq %xmm8, %xmm4
pmovzxbq 18(%rsp), %xmm5
pmovzxwd %xmm8, %xmm6
pmovzxwd 24(%rsp), %xmm7
pmovzxwq %xmm8, %xmm12
pmovzxwq 20(%rsp), %xmm13
pmovzxdq %xmm8, %xmm14
pmovzxdq 24(%rsp), %xmm15

addq $0x40, %rsp
