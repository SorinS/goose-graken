; count up to the first argument, with a NASM local label (count.loop)
section .text
global count:function
count:
    xor eax, eax
.loop:
    add eax, 1
    cmp eax, edi
    jne .loop
    ret
