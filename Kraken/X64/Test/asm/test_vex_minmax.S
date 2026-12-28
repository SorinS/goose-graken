# Test: the VEX forms of pminu, pmins, pmaxu and pmaxs on bytes, words and doublewords, on xmm
# and ymm
# Requires: avx2

# A frame of 256 bytes on Kraken's stack, 256-byte aligned
subq $0x100, %rsp
movq $7099220573187735643, %rax
movq %rax, 0(%rsp)
movq $1860970710487317162, %rax
movq %rax, 8(%rsp)
movq $140739619061929, %rax
movq %rax, 16(%rsp)
movq $9178758253043056512, %rax
movq %rax, 24(%rsp)
movq $-8646859258010584991, %rax
movq %rax, 32(%rsp)
movq $-3792079907718100813, %rax
movq %rax, 40(%rsp)
movq $-1959755836997097944, %rax
movq %rax, 48(%rsp)
movq $2030248888905665830, %rax
movq %rax, 56(%rsp)
movq $9151315525141823487, %rax
movq %rax, 64(%rsp)
movq $-2557811429589830528, %rax
movq %rax, 72(%rsp)
movq $71916304637821002, %rax
movq %rax, 80(%rsp)
movq $-61629545865778432, %rax
movq %rax, 88(%rsp)
movq $-6810051366330875038, %rax
movq %rax, 96(%rsp)
movq $2251288443651682325, %rax
movq %rax, 104(%rsp)
movq $412521739757361839, %rax
movq %rax, 112(%rsp)
movq $7774399656064686753, %rax
movq %rax, 120(%rsp)
vmovdqu 0(%rsp), %ymm14
vmovdqu 32(%rsp), %ymm15

vpminub %ymm15, %ymm14, %ymm0
vpcmpeqd %ymm1, %ymm1, %ymm1
vpminuw 32(%rsp), %xmm14, %xmm1
vpminud %ymm15, %ymm14, %ymm2
vpminsb 64(%rsp), %ymm14, %ymm3
vpminsw %ymm15, %ymm14, %ymm4
vpcmpeqd %ymm5, %ymm5, %ymm5
vpminsd %xmm15, %xmm14, %xmm5
vpmaxub %ymm15, %ymm14, %ymm6
vpmaxuw %ymm15, %ymm14, %ymm7
vpmaxud 96(%rsp), %ymm15, %ymm8
vpcmpeqd %ymm9, %ymm9, %ymm9
vpmaxsb %xmm15, %xmm14, %xmm9
vpmaxsw 64(%rsp), %ymm15, %ymm10
vpmaxsd %ymm15, %ymm14, %ymm11
addq $0x100, %rsp
