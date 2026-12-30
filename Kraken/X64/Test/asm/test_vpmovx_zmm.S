# Test: pmovzx and pmovsx into zmm (EVEX): from 32 bytes of memory, which the forms with lanes of half
# the destination's width read (bw, wd, dq), every byte used; from an xmm register and from 16 or fewer
# bytes of memory (bd, bq, wd, wq); and a VEX form into ymm, which clears bits 256 to 511
# Requires: avx512f avx512bw

# A frame of 256 bytes on Kraken's stack, 256-byte aligned
subq $0x100, %rsp
movq $-72363252039554433, %rax
movq %rax, 0(%rsp)
movq $14695522669419410, %rax
movq %rax, 8(%rsp)
movq $-7575618597176836247, %rax
movq %rax, 16(%rsp)
movq $-9178061542359277757, %rax
movq %rax, 24(%rsp)
movq $72340149154588883, %rax
movq %rax, 32(%rsp)
movq $6593315157813225268, %rax
movq %rax, 40(%rsp)
vmovdqu 0(%rsp), %xmm14

vpmovzxbw 0(%rsp), %zmm0
vpmovzxwd 3(%rsp), %zmm1
vpmovzxdq 16(%rsp), %zmm2
vpmovsxbw 9(%rsp), %zmm3
vpmovsxwd 0(%rsp), %zmm4
vpmovsxdq 5(%rsp), %zmm5
vpmovzxbd %xmm14, %zmm6
vpmovsxbq 24(%rsp), %zmm7
vpmovsxwd %xmm14, %ymm8
vpmovzxwq 2(%rsp), %zmm9
vpternlogd $0xff, %zmm10, %zmm10, %zmm10
vpmovsxbw 8(%rsp), %ymm10
addq $0x100, %rsp
