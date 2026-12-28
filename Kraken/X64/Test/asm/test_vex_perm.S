# Test: AVX2's vpermd, vpermq, vinserti128, vextracti128, vperm2i128 and vpbroadcast, from registers
# and memory
# Requires: avx2

# A frame of 256 bytes on Kraken's stack, 256-byte aligned
subq $0x100, %rsp
movq $-1850849772582182146, %rax
movq %rax, 0(%rsp)
movq $-4998735877798873019, %rax
movq %rax, 8(%rsp)
movq $395536591161822098, %rax
movq %rax, 16(%rsp)
movq $-2216729364028894530, %rax
movq %rax, 24(%rsp)
movq $-613268304246709690, %rax
movq %rax, 32(%rsp)
movq $5805997879678155330, %rax
movq %rax, 40(%rsp)
movq $-740957273452746885, %rax
movq %rax, 48(%rsp)
movq $-475975615155219167, %rax
movq %rax, 56(%rsp)
movq $4163265245560139312, %rax
movq %rax, 64(%rsp)
movq $7113936079184704894, %rax
movq %rax, 72(%rsp)
movq $3406756200557742987, %rax
movq %rax, 80(%rsp)
movq $5100980748780603758, %rax
movq %rax, 88(%rsp)
movq $-6492154386888530648, %rax
movq %rax, 96(%rsp)
movq $-2393592718762660378, %rax
movq %rax, 104(%rsp)
movq $-7320130482375552029, %rax
movq %rax, 112(%rsp)
movq $-2958541105720795597, %rax
movq %rax, 120(%rsp)
vmovdqu 0(%rsp), %ymm14
vmovdqu 32(%rsp), %ymm15
vmovdqu 64(%rsp), %ymm13

vpermd %ymm14, %ymm13, %ymm0
vpermd 32(%rsp), %ymm13, %ymm1
vpermq $0x1b, %ymm14, %ymm2
vpermq $0x4e, 96(%rsp), %ymm3
vinserti128 $1, %xmm15, %ymm14, %ymm4
vinserti128 $0, 104(%rsp), %ymm15, %ymm5
vpcmpeqd %ymm6, %ymm6, %ymm6
vextracti128 $1, %ymm14, %xmm6
vextracti128 $0, %ymm15, 128(%rsp)
vpcmpeqd %ymm7, %ymm7, %ymm7
vmovdqu 128(%rsp), %xmm7
vperm2i128 $0x31, %ymm15, %ymm14, %ymm8
vpbroadcastb %xmm15, %ymm9
vpcmpeqd %ymm10, %ymm10, %ymm10
vpbroadcastw 34(%rsp), %xmm10
vpcmpeqd %ymm11, %ymm11, %ymm11
vpbroadcastd %xmm14, %xmm11
vpbroadcastq 40(%rsp), %ymm12
addq $0x100, %rsp
