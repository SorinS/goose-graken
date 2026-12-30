; The fixtures' entry and the functions the checked files call outside them. Not one of the checked
; files: the byte check reads only the files a MANIFEST pins. _start calls a function of each set,
; then exits; ext is caller.asm's outside function, grid_cell_gg_asm_division_by_zero the panic
; routine goose-goose's grid_cell files call, under the prefix their objects take.
section .text
global _start
global ext
global grid_cell_gg_asm_division_by_zero
extern add3, line_add3, count, caller, grid_cell_gg_function_2, hash_rounds_gg_function_1
_start:
	mov	edi, 4
	call	add3
	call	line_add3
	mov	edi, 3
	call	count
	call	caller
	mov	edi, 100
	mov	esi, 7
	mov	edx, 1
	call	grid_cell_gg_function_2
	mov	edi, 10
	mov	esi, 1
	call	hash_rounds_gg_function_1
	mov	eax, 60
	xor	edi, edi
	syscall
ext:
	ret
grid_cell_gg_asm_division_by_zero:
	mov	eax, 60
	mov	edi, 1
	syscall
