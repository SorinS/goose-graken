# Test: pextrb, pextrw, pextrd and pextrq to registers and memory, and pinsrb, pinsrw, pinsrd
# and pinsrq from registers and memory, with lane indexes past the register (taken modulo)

# The stack should be dqword-aligned (so all m128 ops are OK)
subq $0x40, %rsp
movq $-9151172371732791041, %rax
movq %rax, 0(%rsp)
movq $-7854278847465610881, %rax
movq %rax, 8(%rsp)
movq $32782495892046079, %rax
movq %rax, 16(%rsp)
movq $-107784807068068686, %rax
movq %rax, 24(%rsp)
movq $-1075915013806194880, %rax
movq %rax, 32(%rsp)
movq $9169426154329604479, %rax
movq %rax, 40(%rsp)
movq $130887239640359168, %rax
movq %rax, 48(%rsp)
movq $-107806011311095300, %rax
movq %rax, 56(%rsp)
movdqa 0(%rsp), %xmm8
movdqa 16(%rsp), %xmm9
movdqa 32(%rsp), %xmm10
movdqa 48(%rsp), %xmm11

# Extract to 32-bit registers (zero-extended into 64 bits) and to memory
movq $-1, %rax
movq $-1, %rbx
movq $-1, %rcx
movq $-1, %rdx
pextrb $13, %xmm8, %eax
pextrw $6, %xmm8, %ebx
pextrd $3, %xmm8, %ecx
pextrq $1, %xmm8, %rdx
pextrb $0x1f, %xmm9, %esi
pextrw $0x0b, %xmm9, %edi
pextrb $5, %xmm9, 32(%rsp)
pextrw $2, %xmm9, 34(%rsp)
pextrd $1, %xmm9, 36(%rsp)
pextrq $0, %xmm9, 40(%rsp)
movdqa 32(%rsp), %xmm7
# Insert from registers and from memory
movdqa %xmm10, %xmm0
pinsrb $7, %eax, %xmm0
pinsrb $0x13, 16(%rsp), %xmm0
movdqa %xmm10, %xmm1
pinsrw $5, %ebx, %xmm1
pinsrw $9, 18(%rsp), %xmm1
movdqa %xmm10, %xmm2
pinsrd $2, %ecx, %xmm2
pinsrd $1, 20(%rsp), %xmm2
movdqa %xmm10, %xmm3
pinsrq $1, %rdx, %xmm3
pinsrq $0, 24(%rsp), %xmm3
# A legacy insert keeps the bits above 128
vmovdqu 0(%rsp), %ymm4
pinsrb $0, %eax, %xmm4

addq $0x40, %rsp
