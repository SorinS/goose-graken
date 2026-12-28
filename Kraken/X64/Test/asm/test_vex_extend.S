# Test: the VEX forms of pmovzx and pmovsx, into xmm and ymm, from a register and from memory (as many
# bytes as they use, unaligned)
# Requires: avx2

# A frame of 256 bytes on Kraken's stack, 256-byte aligned
subq $0x100, %rsp
movq $-9193536786117142400, %rax
movq %rax, 0(%rsp)
movq $-9176646928736229761, %rax
movq %rax, 8(%rsp)
movq $7421790904425381887, %rax
movq %rax, 16(%rsp)
movq $9154268869223743485, %rax
movq %rax, 24(%rsp)
movq $67819522173730573, %rax
movq %rax, 32(%rsp)
movq $496522956297863296, %rax
movq %rax, 40(%rsp)
movq $-3044432529909677825, %rax
movq %rax, 48(%rsp)
movq $9187161820417228928, %rax
movq %rax, 56(%rsp)
movq $7080822672933898733, %rax
movq %rax, 64(%rsp)
movq $-8021842173134320008, %rax
movq %rax, 72(%rsp)
movq $1244260287454809753, %rax
movq %rax, 80(%rsp)
movq $-1378718076770340392, %rax
movq %rax, 88(%rsp)
movq $-2082029816005097156, %rax
movq %rax, 96(%rsp)
movq $-6278354813163123968, %rax
movq %rax, 104(%rsp)
movq $4718630536328623772, %rax
movq %rax, 112(%rsp)
movq $1210216824132662204, %rax
movq %rax, 120(%rsp)
vmovdqu 0(%rsp), %ymm14

vpmovzxbw %xmm14, %ymm0
vpmovzxbd 8(%rsp), %ymm1
vpcmpeqd %ymm2, %ymm2, %ymm2
vpmovzxbq %xmm14, %xmm2
vpmovzxwd 16(%rsp), %ymm3
vpmovzxwq %xmm14, %ymm4
vpcmpeqd %ymm5, %ymm5, %ymm5
vpmovzxdq 40(%rsp), %xmm5
vpmovsxbw 32(%rsp), %ymm6
vpcmpeqd %ymm7, %ymm7, %ymm7
vpmovsxbd %xmm14, %xmm7
vpmovsxbq 36(%rsp), %ymm8
vpmovsxwd %xmm14, %ymm9
vpcmpeqd %ymm10, %ymm10, %ymm10
vpmovsxwq 44(%rsp), %xmm10
vpmovsxdq %xmm14, %ymm11
addq $0x100, %rsp
