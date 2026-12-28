# Test: ptest sets zf when the AND of its operands is zero and cf when the AND of the source with
# the complement of the destination is, clearing af, of, pf and sf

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

movdqa %xmm8, %xmm0
pxor %xmm1, %xmm1
ptest %xmm1, %xmm0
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
ptest %xmm0, %xmm0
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
pcmpeqd %xmm2, %xmm2
ptest %xmm2, %xmm0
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
ptest %xmm0, %xmm2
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
ptest 16(%rsp), %xmm9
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
ptest %xmm9, %xmm10

addq $0x40, %rsp
