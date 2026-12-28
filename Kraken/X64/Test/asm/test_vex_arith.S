# Test: the VEX forms of psub, pmull, pmulhw, pmuludq and pshufb on xmm and ymm, from registers and
# unaligned memory; a VEX form on xmm clears the bits of its register above 128
# Requires: avx2

# A frame of 256 bytes on Kraken's stack, 256-byte aligned
subq $0x100, %rsp
movq $6988224285587455390, %rax
movq %rax, 0(%rsp)
movq $-7058038107412746721, %rax
movq %rax, 8(%rsp)
movq $-6485551318383750052, %rax
movq %rax, 16(%rsp)
movq $-9211170144335620939, %rax
movq %rax, 24(%rsp)
movq $7669121085011958916, %rax
movq %rax, 32(%rsp)
movq $2565022269125452900, %rax
movq %rax, 40(%rsp)
movq $4584294212284226205, %rax
movq %rax, 48(%rsp)
movq $-5771410606366057090, %rax
movq %rax, 56(%rsp)
movq $8106618969378786303, %rax
movq %rax, 64(%rsp)
movq $9223091107347267522, %rax
movq %rax, 72(%rsp)
movq $-186365073456920, %rax
movq %rax, 80(%rsp)
movq $9223370939499009151, %rax
movq %rax, 88(%rsp)
movq $5678881709299814063, %rax
movq %rax, 96(%rsp)
movq $8517778901650832070, %rax
movq %rax, 104(%rsp)
movq $-8539595645799164155, %rax
movq %rax, 112(%rsp)
movq $433069419903164869, %rax
movq %rax, 120(%rsp)
vmovdqu 0(%rsp), %ymm14
vmovdqu 32(%rsp), %ymm15

# xmm destinations are all ones first: a VEX form on xmm clears the bits above 128
vpcmpeqd %ymm0, %ymm0, %ymm0
vpsubb %xmm15, %xmm14, %xmm0
vpsubw 72(%rsp), %ymm14, %ymm1
vpsubd %ymm14, %ymm15, %ymm2
vpcmpeqd %ymm3, %ymm3, %ymm3
vpsubq 40(%rsp), %xmm15, %xmm3
vpmullw %ymm15, %ymm14, %ymm4
vpcmpeqd %ymm5, %ymm5, %ymm5
vpmulld 8(%rsp), %xmm14, %xmm5
vpmulld %ymm15, %ymm14, %ymm6
vpmulhw %ymm15, %ymm14, %ymm7
vpcmpeqd %ymm8, %ymm8, %ymm8
vpmulhw 64(%rsp), %xmm15, %xmm8
vpmuludq %ymm15, %ymm14, %ymm9
vpcmpeqd %ymm10, %ymm10, %ymm10
vpmuludq 96(%rsp), %xmm14, %xmm10
vpshufb %ymm15, %ymm14, %ymm11
vpcmpeqd %ymm12, %ymm12, %ymm12
vpshufb 64(%rsp), %xmm15, %xmm12
addq $0x100, %rsp
