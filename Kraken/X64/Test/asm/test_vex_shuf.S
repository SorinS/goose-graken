# Test: the VEX forms of pshufd, pshufhw and pshuflw on xmm and ymm, and vzeroupper
# Requires: avx2

# A frame of 256 bytes on Kraken's stack, 256-byte aligned
subq $0x100, %rsp
movq $7913547892401838603, %rax
movq %rax, 0(%rsp)
movq $-188118555908535334, %rax
movq %rax, 8(%rsp)
movq $-5510918365495764862, %rax
movq %rax, 16(%rsp)
movq $-5610814418557194738, %rax
movq %rax, 24(%rsp)
movq $1992456226595388536, %rax
movq %rax, 32(%rsp)
movq $-1361371656962510166, %rax
movq %rax, 40(%rsp)
movq $1388056340603388968, %rax
movq %rax, 48(%rsp)
movq $3644620024909754530, %rax
movq %rax, 56(%rsp)
movq $2974280381518386375, %rax
movq %rax, 64(%rsp)
movq $-2198667340138741726, %rax
movq %rax, 72(%rsp)
movq $249437538063759549, %rax
movq %rax, 80(%rsp)
movq $-5712873131679040825, %rax
movq %rax, 88(%rsp)
movq $5111456597240303283, %rax
movq %rax, 96(%rsp)
movq $4976983759818954440, %rax
movq %rax, 104(%rsp)
movq $8233247979826841388, %rax
movq %rax, 112(%rsp)
movq $-109204900520142989, %rax
movq %rax, 120(%rsp)
vmovdqu 0(%rsp), %ymm14
vmovdqu 32(%rsp), %ymm15

vpshufd $0x1b, %ymm14, %ymm0
vpcmpeqd %ymm1, %ymm1, %ymm1
vpshufd $0xb1, 32(%rsp), %xmm1
vpshufhw $0x1b, %ymm15, %ymm2
vpshufhw $0x4e, 64(%rsp), %ymm3
vpcmpeqd %ymm4, %ymm4, %ymm4
vpshuflw $0xe4, %xmm14, %xmm4
vpshuflw $0x93, 96(%rsp), %ymm5

# vzeroupper clears every vector register above 128 bits
vzeroupper
vpshufd $0x4e, %ymm14, %ymm6
vmovdqu 0(%rsp), %ymm7
addq $0x100, %rsp
