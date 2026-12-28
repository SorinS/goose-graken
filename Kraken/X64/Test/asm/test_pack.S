# Test: packsswb, packssdw, packuswb and packusdw narrow the destination's lanes and then the
# source's, with signed or unsigned saturation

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
packsswb %xmm9, %xmm0
movdqa %xmm10, %xmm1
packsswb 48(%rsp), %xmm1
movdqa %xmm8, %xmm2
packssdw %xmm9, %xmm2
movdqa %xmm10, %xmm3
packssdw 48(%rsp), %xmm3
movdqa %xmm8, %xmm4
packuswb %xmm9, %xmm4
movdqa %xmm10, %xmm5
packuswb 48(%rsp), %xmm5
movdqa %xmm8, %xmm6
packusdw %xmm9, %xmm6
movdqa %xmm10, %xmm7
packusdw 48(%rsp), %xmm7

addq $0x40, %rsp
