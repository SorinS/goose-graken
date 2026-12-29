; add3(a) = a + 3: add3.s in NASM syntax, with %line lines as goose-goose writes them
bits 64
default rel
section .text
%line 1+0 add3.goose
global add3:function
add3:
%line 2+0 add3.goose
	lea	rax, [rdi+3]
	ret
