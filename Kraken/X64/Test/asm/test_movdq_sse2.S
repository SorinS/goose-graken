# Test: SSE2 movd and movq between xmm registers and general-purpose registers or memory: a load
# zeroes the xmm register up to bit 127 and keeps the bits above; movq xmm to xmm zeroes the
# high quadword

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

movq $0x0123456789abcdef, %rax
movl $0x89abcdef, %ebx
vmovdqu 0(%rsp), %ymm0
movq %rax, %xmm0
vmovdqu 0(%rsp), %ymm1
movd %ebx, %xmm1
vmovdqu 0(%rsp), %ymm2
movq 24(%rsp), %xmm2
vmovdqu 0(%rsp), %ymm3
movd 28(%rsp), %xmm3
vmovdqu 0(%rsp), %ymm4
movq %xmm9, %xmm4
movq %xmm8, %rcx
movd %xmm8, %edx
movq $-1, %rsi
movd %xmm9, %esi
movq %xmm10, 32(%rsp)
movd %xmm9, 40(%rsp)
movdqa 32(%rsp), %xmm5

addq $0x40, %rsp
