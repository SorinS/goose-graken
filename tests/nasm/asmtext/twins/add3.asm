; add3(a) = a + 3: add3.s in NASM syntax
bits 64
default rel
section .text
global add3:function
add3:
	lea	rax, [rdi+3]
	ret
