; clmul64(a, b): the carry-less product of two 64-bit polynomials over GF(2), 128 bits in rdx:rax
; (System V: a in rdi, b in rsi). The step of GHASH and of CRC folding, through the SSE2 moves and
; PCLMULQDQ.
bits 64
default rel
section .text
global clmul64:function
clmul64:
    movq xmm0, rdi
    movq xmm1, rsi
    pclmulqdq xmm0, xmm1, 0x00
    movq rax, xmm0
    pextrq rdx, xmm0, 1
    ret
