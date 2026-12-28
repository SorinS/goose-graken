# Test: the VEX forms of pcmpeq and pcmpgt on bytes, words, doublewords and quadwords, with equal
# and unequal lanes and the signed limits, on xmm and ymm
# Requires: avx2

# A frame of 256 bytes on Kraken's stack, 256-byte aligned
subq $0x100, %rsp
movq $-967363134102938200, %rax
movq %rax, 0(%rsp)
movq $-7332359924449366222, %rax
movq %rax, 8(%rsp)
movq $7703886297025284220, %rax
movq %rax, 16(%rsp)
movq $-3246709550024634465, %rax
movq %rax, 24(%rsp)
movq $-967363134102938200, %rax
movq %rax, 32(%rsp)
movq $-7332359925271449806, %rax
movq %rax, 40(%rsp)
movq $565393240798333052, %rax
movq %rax, 48(%rsp)
movq $-7076343507042194327, %rax
movq %rax, 56(%rsp)
movq $-9187482884271711233, %rax
movq %rax, 64(%rsp)
movq $9187484527172288375, %rax
movq %rax, 72(%rsp)
movq $3818771826444599319, %rax
movq %rax, 80(%rsp)
movq $-9187342144608927667, %rax
movq %rax, 88(%rsp)
movq $-140737488322305, %rax
movq %rax, 96(%rsp)
movq $-576679570642829441, %rax
movq %rax, 104(%rsp)
movq $-259482607524801, %rax
movq %rax, 112(%rsp)
movq $2810245617718001791, %rax
movq %rax, 120(%rsp)
vmovdqu 0(%rsp), %ymm14
vmovdqu 32(%rsp), %ymm15

vpcmpeqb %ymm15, %ymm14, %ymm0
vpcmpeqw 32(%rsp), %ymm14, %ymm1
vpcmpeqd %ymm15, %ymm14, %ymm2
vpcmpeqq %ymm15, %ymm14, %ymm3
vpcmpeqd %ymm4, %ymm4, %ymm4
vpcmpeqb %xmm15, %xmm14, %xmm4
vpcmpeqd %ymm5, %ymm5, %ymm5
vpcmpeqq 32(%rsp), %xmm14, %xmm5
vpcmpgtb %ymm15, %ymm14, %ymm6
vpcmpgtw 64(%rsp), %ymm14, %ymm7
vpcmpgtd %ymm14, %ymm15, %ymm8
vpcmpgtq 96(%rsp), %ymm15, %ymm9
vpcmpeqd %ymm10, %ymm10, %ymm10
vpcmpgtb %xmm15, %xmm14, %xmm10
vpcmpeqd %ymm11, %ymm11, %ymm11
vpcmpgtq 64(%rsp), %xmm14, %xmm11
vmovdqu 64(%rsp), %ymm12
vpcmpgtb 96(%rsp), %ymm12, %ymm13
addq $0x100, %rsp
