# Test: crc32 (SSE4.2) accumulates the CRC-32C of 8, 16, 32 and 64 bits of its source into its
# destination, from registers and memory; the flags are unchanged

# The flags stay as the last addq leaves them.
movq $-1, %rax
addq $1, %rax
# The CRC-32C of "123456789" a byte at a time from all ones: 0x1cf96d7c before the final complement.
movl $-1, %eax
movb $49, %bl
crc32b %bl, %eax
movb $50, %bl
crc32b %bl, %eax
movb $51, %bl
crc32b %bl, %eax
movb $52, %bl
crc32b %bl, %eax
movb $53, %bl
crc32b %bl, %eax
movb $54, %bl
crc32b %bl, %eax
movb $55, %bl
crc32b %bl, %eax
movb $56, %bl
crc32b %bl, %eax
movb $57, %bl
crc32b %bl, %eax
# The other widths, from registers; a 64-bit destination keeps only the new CRC, zero-extended.
movq $0x0123456789abcdef, %rdx
movl $0x12345678, %ecx
crc32w %dx, %ecx
movq $-1, %rsi
crc32l %edx, %esi
movq $-1, %rdi
crc32q %rdx, %rdi
movq $0x7fffffff00000000, %r8
crc32b %dl, %r8
movq $-1, %r9
crc32 %dl, %r9d
# From memory.
pushq %rdx
movq $0x55555555, %r10
crc32b (%rsp), %r10d
movq $0x55555555, %r11
crc32w (%rsp), %r11d
movq $0x55555555, %r12
crc32l (%rsp), %r12d
movq $0x55555555, %r13
crc32q (%rsp), %r13
movq $-1, %r14
crc32b 7(%rsp), %r14
popq %rdx
