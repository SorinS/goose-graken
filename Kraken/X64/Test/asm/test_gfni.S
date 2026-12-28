# Test: gf2p8mulb, gf2p8affineqb and gf2p8affineinvqb: products of bytes in GF(2^8), affine
# transformations by the identity, the AES matrix and other matrices, from registers and memory
# Requires: gfni

# The stack should be dqword-aligned (so all m128 ops are OK)
subq $0x50, %rsp
movq $7002664860023442459, %rax
movq %rax, 0(%rsp)
movq $3872982626502034966, %rax
movq %rax, 8(%rsp)
movq $72624976668147840, %rax
movq %rax, 16(%rsp)
movq $72624976668147840, %rax
movq %rax, 24(%rsp)
movq $-1016749673337160456, %rax
movq %rax, 32(%rsp)
movq $-1016749673337160456, %rax
movq %rax, 40(%rsp)
movq $8999366892653588108, %rax
movq %rax, 48(%rsp)
movq $-1967953301940877400, %rax
movq %rax, 56(%rsp)
movq $-48694067175685888, %rax
movq %rax, 64(%rsp)
movq $-48694067175685888, %rax
movq %rax, 72(%rsp)

movdqa 0(%rsp), %xmm15
movdqa 48(%rsp), %xmm14
# Products of bytes in GF(2^8).
movdqa %xmm15, %xmm0
gf2p8mulb %xmm14, %xmm0
movdqa 64(%rsp), %xmm1
gf2p8mulb 64(%rsp), %xmm1
# The identity matrix, with and without a constant; the AES matrix; any matrix.
movdqa %xmm15, %xmm2
gf2p8affineqb $0, 16(%rsp), %xmm2
movdqa %xmm15, %xmm3
gf2p8affineqb $0xa5, 16(%rsp), %xmm3
movdqa %xmm15, %xmm4
gf2p8affineqb $0x63, 32(%rsp), %xmm4
movdqa %xmm15, %xmm5
gf2p8affineqb $0x17, %xmm14, %xmm5
# Of the inverses: with the AES matrix and 0x63, the S-box.
movdqa 64(%rsp), %xmm6
gf2p8affineinvqb $0x63, 32(%rsp), %xmm6
movdqa %xmm15, %xmm7
gf2p8affineinvqb $0x63, 32(%rsp), %xmm7
movdqa %xmm15, %xmm8
gf2p8affineinvqb $0, %xmm14, %xmm8

addq $0x50, %rsp
