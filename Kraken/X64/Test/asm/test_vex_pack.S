# Test: the VEX forms of packss, packus, palignr, pblendw and pblendvb, and AVX2's vpblendd, on xmm
# and ymm (vpblendvb's mask a register of its own)
# Requires: avx2

# A frame of 256 bytes on Kraken's stack, 256-byte aligned
subq $0x100, %rsp
movq $-36126651423096865, %rax
movq %rax, 0(%rsp)
movq $3458772756105986176, %rax
movq %rax, 8(%rsp)
movq $-7169730604498878337, %rax
movq %rax, 16(%rsp)
movq $-9223230746448134016, %rax
movq %rax, 24(%rsp)
movq $-9202965648953540609, %rax
movq %rax, 32(%rsp)
movq $9154433205409906496, %rax
movq %rax, 40(%rsp)
movq $-6413406798874706090, %rax
movq %rax, 48(%rsp)
movq $36227262776115455, %rax
movq %rax, 56(%rsp)
movq $-2747402671135688747, %rax
movq %rax, 64(%rsp)
movq $-1775410869214263903, %rax
movq %rax, 72(%rsp)
movq $2778699869115276341, %rax
movq %rax, 80(%rsp)
movq $-2969330704229664644, %rax
movq %rax, 88(%rsp)
movq $-6509602797385080044, %rax
movq %rax, 96(%rsp)
movq $205482353908479692, %rax
movq %rax, 104(%rsp)
movq $7317708685873898788, %rax
movq %rax, 112(%rsp)
movq $3550059239959777821, %rax
movq %rax, 120(%rsp)
vmovdqu 0(%rsp), %ymm14
vmovdqu 32(%rsp), %ymm15
vmovdqu 96(%rsp), %ymm13

vpacksswb %ymm15, %ymm14, %ymm0
vpackssdw 64(%rsp), %ymm14, %ymm1
vpcmpeqd %ymm2, %ymm2, %ymm2
vpackuswb %xmm15, %xmm14, %xmm2
vpackusdw %ymm15, %ymm14, %ymm3
vpalignr $5, %ymm15, %ymm14, %ymm4
vpcmpeqd %ymm5, %ymm5, %ymm5
vpalignr $20, 64(%rsp), %xmm14, %xmm5
vpblendw $0xa5, %ymm15, %ymm14, %ymm6
vpcmpeqd %ymm7, %ymm7, %ymm7
vpblendw $0x3c, 96(%rsp), %xmm15, %xmm7
vpblendd $0x5a, %ymm15, %ymm14, %ymm8
vpcmpeqd %ymm9, %ymm9, %ymm9
vpblendd $0x03, 64(%rsp), %xmm14, %xmm9
vpblendvb %ymm13, %ymm15, %ymm14, %ymm10
vpcmpeqd %ymm11, %ymm11, %ymm11
vpblendvb %xmm13, 64(%rsp), %xmm15, %xmm11
addq $0x100, %rsp
