# Test: the VEX forms of pinsr and pextr on bytes, words, doublewords and quadwords, with registers
# and memory, and vptest on xmm and ymm
# Requires: avx2

# A frame of 256 bytes on Kraken's stack, 256-byte aligned
subq $0x100, %rsp
movq $8372143557269804685, %rax
movq %rax, 0(%rsp)
movq $-8761934134358989214, %rax
movq %rax, 8(%rsp)
movq $-7344376854858128897, %rax
movq %rax, 16(%rsp)
movq $-7048317072370496394, %rax
movq %rax, 24(%rsp)
movq $2126399708769643930, %rax
movq %rax, 32(%rsp)
movq $-7503291905896572504, %rax
movq %rax, 40(%rsp)
movq $-5253175769576709142, %rax
movq %rax, 48(%rsp)
movq $-6774627355703079493, %rax
movq %rax, 56(%rsp)
movq $1578396227485435474, %rax
movq %rax, 64(%rsp)
movq $-6292923311996810062, %rax
movq %rax, 72(%rsp)
movq $-1373169657581914693, %rax
movq %rax, 80(%rsp)
movq $7896726276931560900, %rax
movq %rax, 88(%rsp)
movq $3004800209197120485, %rax
movq %rax, 96(%rsp)
movq $-5586226045437566889, %rax
movq %rax, 104(%rsp)
movq $-3659918310736237946, %rax
movq %rax, 112(%rsp)
movq $-7188953399914292476, %rax
movq %rax, 120(%rsp)
vmovdqu 0(%rsp), %ymm14
vmovdqu 32(%rsp), %ymm15

movq $0x1122334455667788, %r15
vpcmpeqd %ymm0, %ymm0, %ymm0
vpinsrb $9, %r15d, %xmm14, %xmm0
vpcmpeqd %ymm1, %ymm1, %ymm1
vpinsrw $3, 40(%rsp), %xmm15, %xmm1
vpinsrd $2, %r15d, %xmm14, %xmm2
vpinsrq $1, %r15, %xmm15, %xmm3
vpinsrq $0, 48(%rsp), %xmm14, %xmm4
vpinsrb $31, 7(%rsp), %xmm14, %xmm5

vpextrb $5, %xmm14, %eax
vpextrw $7, %xmm14, %ebx
vpextrd $3, %xmm15, %ecx
vpextrq $1, %xmm15, %rdx
vpextrb $17, %xmm15, %esi
vpextrw $2, %xmm14, 128(%rsp)
movzwl 128(%rsp), %edi
vpextrd $1, %xmm14, 132(%rsp)
movl 132(%rsp), %r13d
vpextrq $0, %xmm15, 136(%rsp)
movq 136(%rsp), %r14

# vptest: zf and cf of each into r12
xorl %r12d, %r12d
vptest %ymm15, %ymm14
setz %r8b
sets %r9b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movzbl %r9b, %r9d
movzbl %r10b, %r10d
movzbl %r11b, %r11d
leaq (%r8,%r9,2), %r8
leaq (%r8,%r10,4), %r8
leaq (%r8,%r11,8), %r8
shlq $4, %r12
orq %r8, %r12
vpxor %xmm6, %xmm6, %xmm6
vptest %ymm6, %ymm14
setz %r8b
sets %r9b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movzbl %r9b, %r9d
movzbl %r10b, %r10d
movzbl %r11b, %r11d
leaq (%r8,%r9,2), %r8
leaq (%r8,%r10,4), %r8
leaq (%r8,%r11,8), %r8
shlq $4, %r12
orq %r8, %r12
vptest %ymm14, %ymm14
setz %r8b
sets %r9b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movzbl %r9b, %r9d
movzbl %r10b, %r10d
movzbl %r11b, %r11d
leaq (%r8,%r9,2), %r8
leaq (%r8,%r10,4), %r8
leaq (%r8,%r11,8), %r8
shlq $4, %r12
orq %r8, %r12
vptest 32(%rsp), %xmm15
setz %r8b
sets %r9b
setc %r10b
seto %r11b
movzbl %r8b, %r8d
movzbl %r9b, %r9d
movzbl %r10b, %r10d
movzbl %r11b, %r11d
leaq (%r8,%r9,2), %r8
leaq (%r8,%r10,4), %r8
leaq (%r8,%r11,8), %r8
shlq $4, %r12
orq %r8, %r12
addq $0x100, %rsp
