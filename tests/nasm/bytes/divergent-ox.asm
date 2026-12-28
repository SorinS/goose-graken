; nasm-flags: -Ox
; nasm's default optimization (-Ox, also goose-asm's): the only forms it writes as another
; instruction than -O0 does, in Kraken's syntax. The same lines without 'divergent:' read the same.
bits 64
default rel
    mov rax, 1                ; divergent: -Ox writes mov eax, 1 (zero-extends to the same rax)
    mov rax, 0x80000000       ; divergent: -Ox writes mov eax, 0x80000000
    mov r9, 7                 ; divergent: -Ox writes mov r9d, 7
    mov rax, -1
    mov rax, 0x123456789
    mov rax, strict qword 1
    mov rax, strict dword 1
    add rax, 1
    shl rax, 1
