# Test: the VEX forms of the AES instructions: rounds on each 16-byte block of ymm (VAES) and xmm,
# InvMixColumns and key generation, from registers and unaligned memory
# Requires: aes avx2 vaes

# A frame of 256 bytes on Kraken's stack, 256-byte aligned
subq $0x100, %rsp
movq $-58544498205067034, %rax
movq %rax, 0(%rsp)
movq $-6056244120761712252, %rax
movq %rax, 8(%rsp)
movq $3052258271479619760, %rax
movq %rax, 16(%rsp)
movq $1163501276810492139, %rax
movq %rax, 24(%rsp)
movq $3469158553184215778, %rax
movq %rax, 32(%rsp)
movq $6121286895389196735, %rax
movq %rax, 40(%rsp)
movq $-5539118238648343858, %rax
movq %rax, 48(%rsp)
movq $7618037402191720591, %rax
movq %rax, 56(%rsp)
movq $4675161740999299559, %rax
movq %rax, 64(%rsp)
movq $-3804321530109813149, %rax
movq %rax, 72(%rsp)
movq $7236800596691041561, %rax
movq %rax, 80(%rsp)
movq $974195954759958668, %rax
movq %rax, 88(%rsp)
movq $7329467313654431539, %rax
movq %rax, 96(%rsp)
movq $4492038435282634394, %rax
movq %rax, 104(%rsp)
movq $1716312363780058139, %rax
movq %rax, 112(%rsp)
movq $-8065386279540975123, %rax
movq %rax, 120(%rsp)
vmovdqu 0(%rsp), %ymm14
vmovdqu 32(%rsp), %ymm15

vaesenc %ymm15, %ymm14, %ymm0
vaesenclast 32(%rsp), %ymm14, %ymm1
vaesdec %ymm15, %ymm14, %ymm2
vaesdeclast 72(%rsp), %ymm14, %ymm3
vpcmpeqd %ymm4, %ymm4, %ymm4
vaesenc %xmm15, %xmm14, %xmm4
vpcmpeqd %ymm5, %ymm5, %ymm5
vaesenclast 64(%rsp), %xmm14, %xmm5
vpcmpeqd %ymm6, %ymm6, %ymm6
vaesdec 48(%rsp), %xmm15, %xmm6
vpcmpeqd %ymm7, %ymm7, %ymm7
vaesdeclast %xmm14, %xmm15, %xmm7
vpcmpeqd %ymm8, %ymm8, %ymm8
vaesimc %xmm14, %xmm8
vpcmpeqd %ymm9, %ymm9, %ymm9
vaesimc 16(%rsp), %xmm9
vpcmpeqd %ymm10, %ymm10, %ymm10
vaeskeygenassist $0x1b, %xmm15, %xmm10
vpcmpeqd %ymm11, %ymm11, %ymm11
vaeskeygenassist $0x01, 8(%rsp), %xmm11
addq $0x100, %rsp
