; nasm-flags: -O0
; Lines whose instruction nasm writes otherwise than the text says: the same effect, but another
; value of Kraken's syntax. The byte test requires exactly these lines to differ from the decoder's
; reading, each for the reason after 'divergent:'.
bits 64
default rel
    lea rax, [rbx*2]          ; divergent: nasm writes [rbx+rbx] unless nosplit
    lea rax, [rbx*1]          ; divergent: nasm writes [rbx] unless nosplit
    lea rax, [rbx*2+8]        ; divergent: nasm writes [rbx+rbx+8] unless nosplit
    test rax, [rdi]           ; divergent: test r, m has one encoding, test m, r
    xchg rbx, rcx             ; divergent: nasm puts the first register in ModRM.reg, xchg rcx, rbx
    imul rax, 3               ; divergent: nasm writes imul rax, rax, 3
    xchg rax, rax             ; divergent: nasm writes 48 90, nop (and xchg ax, ax as 66 90, which the decoder does not read)
