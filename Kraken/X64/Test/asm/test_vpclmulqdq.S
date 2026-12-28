# Test: the VEX form of pclmulqdq: on each 16-byte block of ymm (VPCLMULQDQ) and on xmm, the
# quadwords bits 0 and 4 of the immediate pick
# Requires: pclmulqdq avx2 vpclmulqdq

# A frame of 256 bytes on Kraken's stack, 256-byte aligned
subq $0x100, %rsp
movq $-3771598052525362801, %rax
movq %rax, 0(%rsp)
movq $-8144221136478283583, %rax
movq %rax, 8(%rsp)
movq $7088795737049126516, %rax
movq %rax, 16(%rsp)
movq $-53610690195967537, %rax
movq %rax, 24(%rsp)
movq $-2063497464677604218, %rax
movq %rax, 32(%rsp)
movq $634777956824239755, %rax
movq %rax, 40(%rsp)
movq $-6656064909758499399, %rax
movq %rax, 48(%rsp)
movq $-7232721193470400128, %rax
movq %rax, 56(%rsp)
movq $-4844085390347043827, %rax
movq %rax, 64(%rsp)
movq $5638809714268479697, %rax
movq %rax, 72(%rsp)
movq $5976902745801009659, %rax
movq %rax, 80(%rsp)
movq $6780699260563884162, %rax
movq %rax, 88(%rsp)
movq $683640353046854230, %rax
movq %rax, 96(%rsp)
movq $-6592707359636237786, %rax
movq %rax, 104(%rsp)
movq $7389616714375888672, %rax
movq %rax, 112(%rsp)
movq $-6832381902022638785, %rax
movq %rax, 120(%rsp)
vmovdqu 0(%rsp), %ymm14
vmovdqu 32(%rsp), %ymm15

vpclmulqdq $0x00, %ymm15, %ymm14, %ymm0
vpclmulqdq $0x01, %ymm15, %ymm14, %ymm1
vpclmulqdq $0x10, 32(%rsp), %ymm14, %ymm2
vpclmulqdq $0x11, %ymm15, %ymm14, %ymm3
vpcmpeqd %ymm4, %ymm4, %ymm4
vpclmulqdq $0x11, %xmm15, %xmm14, %xmm4
vpcmpeqd %ymm5, %ymm5, %ymm5
vpclmulqdq $0x01, 72(%rsp), %xmm15, %xmm5
vpclmulqdq $0xee, %ymm14, %ymm15, %ymm6
addq $0x100, %rsp
