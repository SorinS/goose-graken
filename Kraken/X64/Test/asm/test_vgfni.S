# Test: the VEX forms of gf2p8mulb, gf2p8affineqb and gf2p8affineinvqb on xmm and ymm (the AES
# S-box among them), from registers and memory
# Requires: gfni avx2

# A frame of 256 bytes on Kraken's stack, 256-byte aligned
subq $0x100, %rsp
movq $5772845916140622504, %rax
movq %rax, 0(%rsp)
movq $3583542546505515341, %rax
movq %rax, 8(%rsp)
movq $-358045494511817224, %rax
movq %rax, 16(%rsp)
movq $6156770719295666656, %rax
movq %rax, 24(%rsp)
movq $5551230462254929324, %rax
movq %rax, 32(%rsp)
movq $-1365454236204670934, %rax
movq %rax, 40(%rsp)
movq $251275857029029759, %rax
movq %rax, 48(%rsp)
movq $-7472489436222170136, %rax
movq %rax, 56(%rsp)
movq $8580304558134020262, %rax
movq %rax, 64(%rsp)
movq $-7690520501451500683, %rax
movq %rax, 72(%rsp)
movq $5824765485077310806, %rax
movq %rax, 80(%rsp)
movq $-2548179258696127580, %rax
movq %rax, 88(%rsp)
movq $-1016749673337160456, %rax
movq %rax, 96(%rsp)
movq $-1016749673337160456, %rax
movq %rax, 104(%rsp)
movq $-1016749673337160456, %rax
movq %rax, 112(%rsp)
movq $-1016749673337160456, %rax
movq %rax, 120(%rsp)
vmovdqu 0(%rsp), %ymm14
vmovdqu 32(%rsp), %ymm15
vmovdqu 64(%rsp), %ymm13

vgf2p8mulb %ymm15, %ymm14, %ymm0
vpcmpeqd %ymm1, %ymm1, %ymm1
vgf2p8mulb 32(%rsp), %xmm14, %xmm1
vgf2p8affineqb $0x63, 64(%rsp), %ymm14, %ymm2
vpcmpeqd %ymm3, %ymm3, %ymm3
vgf2p8affineqb $0x00, %xmm13, %xmm15, %xmm3
vgf2p8affineinvqb $0x63, 96(%rsp), %ymm14, %ymm4
vgf2p8affineinvqb $0x05, %ymm13, %ymm15, %ymm5
vpcmpeqd %ymm6, %ymm6, %ymm6
vgf2p8affineinvqb $0, 96(%rsp), %xmm15, %xmm6
addq $0x100, %rsp
