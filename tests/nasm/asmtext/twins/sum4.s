	.text
# sum4: the four numbers of its table, through a loop, a call and a RIP-relative load
	.globl	sum4
	.type	sum4, @function
sum4:
	xorl	%eax, %eax
	movl	$4, %ecx
	leaq	sum4__tbl(%rip), %rdx
sum4__loop:
	addq	(%rdx), %rax
	addq	$8, %rdx
	decl	%ecx
	jne	sum4__loop
	callq	helper
	retq
	.size	sum4, .-sum4
	.globl	helper
	.type	helper, @function
helper:
	movabsq	$0x123456789, %rcx
	imulq	$3, %rax, %rax
	movq	-8(%rsp,%rcx,8), %rdx
	cmovneq	%rdx, %rax
	retq
	.size	helper, .-helper
	.section .rodata
	.p2align 3
sum4__tbl:
	.quad	1
	.quad	2
	.long	3
	.long	4
	.short	5
	.byte	6
	.p2align 3
	.type	tab, @object
tab:
	.quad	-1
