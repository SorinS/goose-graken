# Test: the VEX forms of psraw and psrad (by an immediate, an xmm register and memory), pslldq and
# psrldq, and AVX2's shifts of each lane by a count of its own, with counts of the lane width
# and more
# Requires: avx2

# A frame of 256 bytes on Kraken's stack, 256-byte aligned
subq $0x100, %rsp
movq $-2595175095046589096, %rax
movq %rax, 0(%rsp)
movq $1798363770967296267, %rax
movq %rax, 8(%rsp)
movq $-6816171116381754302, %rax
movq %rax, 16(%rsp)
movq $-4041899006979792233, %rax
movq %rax, 24(%rsp)
movq $2637610130189133941, %rax
movq %rax, 32(%rsp)
movq $-5591603419521211000, %rax
movq %rax, 40(%rsp)
movq $4667110215567117558, %rax
movq %rax, 48(%rsp)
movq $1533377225734692161, %rax
movq %rax, 56(%rsp)
movq $4294967296, %rax
movq %rax, 64(%rsp)
movq $133143986181, %rax
movq %rax, 72(%rsp)
movq $141733920800, %rax
movq %rax, 80(%rsp)
movq $-4294967196, %rax
movq %rax, 88(%rsp)
movq $0, %rax
movq %rax, 96(%rsp)
movq $63, %rax
movq %rax, 104(%rsp)
movq $64, %rax
movq %rax, 112(%rsp)
movq $1000000, %rax
movq %rax, 120(%rsp)
movq $5, %rax
movq %rax, 128(%rsp)
movq $0, %rax
movq %rax, 136(%rsp)
movq $100, %rax
movq %rax, 144(%rsp)
movq $0, %rax
movq %rax, 152(%rsp)
vmovdqu 0(%rsp), %ymm14
vmovdqu 64(%rsp), %ymm13
vmovdqu 96(%rsp), %ymm12
vmovdqu 128(%rsp), %xmm11

vpsraw $3, %ymm14, %ymm0
vpcmpeqd %ymm1, %ymm1, %ymm1
vpsrad $31, %xmm14, %xmm1
vpsraw %xmm11, %ymm14, %ymm2
vpsrad 144(%rsp), %ymm14, %ymm3
vpslldq $3, %ymm14, %ymm4
vpcmpeqd %ymm5, %ymm5, %ymm5
vpsrldq $15, %xmm14, %xmm5
vpslldq $16, %ymm14, %ymm6
vpsllvd %ymm13, %ymm14, %ymm7
vpcmpeqd %ymm8, %ymm8, %ymm8
vpsrlvd 64(%rsp), %xmm14, %xmm8
vpsravd %ymm13, %ymm14, %ymm9
vpsllvq %ymm12, %ymm14, %ymm10
vpsrlvq 96(%rsp), %ymm14, %ymm15
addq $0x100, %rsp
