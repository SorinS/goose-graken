%line 2+0 qr_step.goose
; goose-goose: qr_step(u32, u32, u32) -> u32, line 2, specialization 1, with %line lines
section .text
global gg_function_1:function
gg_function_1:
%line 3+0 qr_step.goose
	mov	edi, edi
	mov	esi, esi
	mov	edx, edx
%line 4+0 qr_step.goose
	add	edi, esi
	xor	edx, edi
%line 5+0 qr_step.goose
	mov	rax, rdx
	shl	eax, 16
	shr	edx, 16
	or	eax, edx
%line 6+0 qr_step.goose
	ret
