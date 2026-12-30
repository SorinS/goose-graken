; An absolute address in code: linked into a position-independent executable with lld's -z notext,
; it makes a dynamic relocation of .text and DT_TEXTREL, under which the loader may patch the code.
; The byte check refuses such a file whatever its MANIFESTs say.
section .text
global textrel_address
extern ext
textrel_address:
	mov	rax, ext
	ret
