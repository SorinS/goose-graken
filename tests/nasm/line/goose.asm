%line 1+0 qr.goose
; Two functions in goose-goose's NASM, with the %line lines it writes before the instructions of each
; Goose line (and some it does not write), which the reader takes as empty lines
bits 64
default rel
section .text
%line 2+0 qr.goose
global qr_step:function
qr_step:
%line 3+0 qr.goose
	mov	edi, edi
	mov	esi, esi
	mov	edx, edx
%line 4+0 qr.goose
	add	edi, esi
%line 5+0 qr.goose
	xor	edx, edi
	mov	rax, rdx
%line 6+0 qr.goose
%line 6+0 qr.goose
	shl	eax, 16
	shr	edx, 16
	or	eax, edx
	ret
%line 9+0 'qr.goose'
global sum4:function
sum4:
	xor	eax, eax
	mov	ecx, 4
	lea	rdx, [sum4__tbl]
.loop:
%line 10+0 "qr.goose" ; the loop's body
	add	rax, [rdx]
	add	rdx, 8
%line 11
	dec	ecx
	jne	.loop
%line 12+1 qr.goose
	call	qr_step
	ret
section .rodata
align 8, db 0
%line 14+0 qr.goose
sum4__tbl:
%line 15+0 qr.goose
	dq	1
	dq	2
	dq	3
	dq	4
%line 16+0 qr.goose
