section .text
extern ext
global caller
caller:
    call ext
    jmp ext
