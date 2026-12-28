# Test: pshufhw and pshuflw shuffle the high or the low words of each block, keeping the others;
# the legacy forms keep the bits above 128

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

pshufhw $0x1b, %xmm8, %xmm0
pshufhw $0xe4, 16(%rsp), %xmm1
pshufhw $0x00, %xmm9, %xmm2
pshuflw $0x1b, %xmm8, %xmm3
pshuflw $0xe4, 16(%rsp), %xmm4
pshuflw $0xff, %xmm9, %xmm5
vmovdqu 0(%rsp), %ymm6
pshuflw $0x4e, %xmm10, %xmm6

addq $0x40, %rsp
