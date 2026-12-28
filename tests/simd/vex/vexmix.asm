; vexmix(a): a sequence of VEX and SSE instructions with no other purpose than that X86WP's rules step
; through them: moves, broadcasts, lane arithmetic, permutes, shifts, blends, extracts and AES.
bits 64
default rel
section .text
global vexmix:function
vexmix:
    vmovq xmm0, rdi
    vpbroadcastq ymm0, xmm0
    vpaddq ymm1, ymm0, ymm0
    vpxor ymm2, ymm1, ymm0
    vpermq ymm3, ymm2, 0x1b
    vpshufd ymm4, ymm3, 0xb1
    vpsrlvq ymm5, ymm4, ymm1
    vpsllq ymm6, ymm5, 3
    vpblendd ymm7, ymm6, ymm4, 0x0f
    vpclmulqdq ymm8, ymm7, ymm0, 0x10
    vaesenc ymm9, ymm8, ymm1
    vpcmpeqd ymm10, ymm9, ymm8
    vpminud ymm11, ymm10, ymm9
    vinserti128 ymm12, ymm11, xmm0, 1
    vextracti128 xmm13, ymm12, 1
    vpextrq rdx, xmm13, 1
    vptest ymm12, ymm11
    vpmovzxbw ymm14, xmm13
    vpblendvb ymm15, ymm14, ymm13, ymm12
    vmovq rax, xmm15
    vzeroupper
    ret
