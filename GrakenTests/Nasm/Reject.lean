module

import GrakenTests.Nasm.Support
meta import GrakenTests.Nasm.Support

/-!
# What the reader refuses

`tests/nasm/reject/nasm-refuses.asm` holds lines nasm refuses and `reader-refuses.asm` lines nasm assembles,
silently or with a warning, whose meaning in Kraken's syntax the reader will not guess (or which Kraken
does not have); `line.asm` holds `%line` lines the reader refuses, some of which nasm refuses and some it
takes. `tools/nasm/fixtures.py` assembled each line alone, after `bits 64` and `default rel`, and
recorded nasm's verdict and first message (`<name>.tsv`). The reader, in the same state, must refuse every
line of all three; the messages are shown side by side.
-/

open Lean Meta Graken.Nasm GrakenTests.Nasm

def rejectRows (text : String) : List (String × String × String) :=
  ((text.splitOn "\n").drop 1).filterMap fun l =>
    match l.splitOn "\t" with
    | [c, v, m] => some (c, v, m)
    | _ => none

/-- Each line with nasm's verdict and the reader's refusal; `nasmMust` is what nasm must have said. -/
def rejectReport (name : String) (nasmMust : String → Bool) : MetaM String := do
  let rows := rejectRows (← IO.FS.readFile s!"tests/nasm/reject/{name}.tsv")
  let mut out : Array String := #[]
  for (line, verdict, msg) in rows do
    unless nasmMust verdict do throwError "{name}: nasm's verdict on '{line}' is {verdict}"
    match parseLineIn { defaultRel := some true } line with
    | .ok _ => throwError "{name}: the reader accepts '{line}'"
    | .error e =>
      let nasm := if verdict == "ok" then "assembles it" else msg
      out := out.push s!"{line}\n  nasm: {nasm}\n  reader: {e}"
  return s!"{name}: the reader refuses all {rows.length} lines\n" ++ "\n".intercalate out.toList

/--
info: nasm-refuses: the reader refuses all 39 lines
movzx eax, [rax]
  nasm: error: invalid operand sizes for instruction
  reader: the size of the source of 'movzx' is not specified: write byte, word or dword
movsx rax, [rax]
  nasm: error: invalid operand sizes for instruction
  reader: the size of the source of 'movsx' is not specified: write byte, word or dword
lea rax, [rip+8]
  nasm: error: symbol `rip' not defined
  reader: nasm has no rip register: write [rel label]
mov rax, qword ptr [rax]
  nasm: error: symbol `ptr' not defined
  reader: 'ptr' is GNU's Intel syntax (QWORD PTR [x]): nasm writes qword [x]
jcxz L
  nasm: error: invalid operand sizes for instruction
  reader: 'jcxz' (a 16-bit address) does not exist in 64-bit mode
loopw L
  nasm: error: invalid operand sizes for instruction
  reader: 'loopw' (a 16-bit address) does not exist in 64-bit mode
push dword 1
  nasm: error: instruction not valid with 32-bit operand size
  reader: 'push dword' has no form in 64-bit mode (push takes a 64-bit or a 16-bit immediate)
push eax
  nasm: error: instruction not valid with 32-bit operand size
  reader: 'push' takes a 64-bit or 16-bit operand in 64-bit mode, not 32 bits
pop eax
  nasm: error: instruction not valid with 32-bit operand size
  reader: 'pop' takes a 64-bit or 16-bit operand in 64-bit mode, not 32 bits
xchg [rax], [rbx]
  nasm: error: invalid combination of opcode and operands
  reader: 'xchg' takes no two memory operands
mov [rax], [rbx]
  nasm: error: invalid combination of opcode and operands
  reader: 'mov' takes no two memory operands
lea rax, rbx
  nasm: error: invalid combination of opcode and operands
  reader: 'lea' takes a memory operand
adcx rax, ebx
  nasm: error: invalid combination of opcode and operands
  reader: the operand sizes do not match (64 and 32 bits)
mulx eax, ebx, rcx
  nasm: error: invalid combination of opcode and operands
  reader: the operand sizes do not match (32 and 64 bits)
lea rax, [rax+rsp*2]
  nasm: error: invalid 64-bit effective address
  reader: rsp cannot be an index register (nasm swaps it with the base): write [rsp + ...] with rsp unscaled first
lea rax, [rsp*2]
  nasm: error: invalid 64-bit effective address
  reader: rsp cannot be an index register (nasm swaps it with the base): write [rsp + ...] with rsp unscaled first
lea rax, [rax*16]
  nasm: error: invalid 64-bit effective address
  reader: invalid scale 16 (1, 2, 4 or 8)
mov rax, [rax+rbx+rcx]
  nasm: error: invalid effective address: too many registers
  reader: more than two registers in an address
mov ax, [eax+rbx]
  nasm: error: impossible combination of address sizes
  reader: the registers of an address must all be 64-bit or all 32-bit
mov al, [bx]
  nasm: error: impossible combination of address sizes
  reader: 16-bit registers (bx) make no address in 64-bit mode
mov sil, ah
  nasm: error: cannot use high byte register in this instruction
  reader: a high-byte register (ah, bh, ch, dh) cannot stand where a REX prefix is needed (r8..r15, spl, bpl, sil, dil, a 64-bit operation)
mov r8b, ah
  nasm: error: cannot use high byte register in this instruction
  reader: a high-byte register (ah, bh, ch, dh) cannot stand where a REX prefix is needed (r8..r15, spl, bpl, sil, dil, a 64-bit operation)
movzx rax, ah
  nasm: error: cannot use high byte register in this instruction
  reader: a high-byte register (ah, bh, ch, dh) cannot stand where a REX prefix is needed (r8..r15, spl, bpl, sil, dil, a 64-bit operation)
shl rax
  nasm: error: invalid combination of opcode and operands
  reader: nasm's 'shl' takes its count: write shl x, 1
add rax
  nasm: error: invalid combination of opcode and operands
  reader: 'add' takes 2 operands, not 1
cmp 1, rax
  nasm: error: invalid combination of opcode and operands
  reader: expected a register or memory operand, not an immediate
mov eax, 12h3
  nasm: error: expression syntax error
  reader: '12h3' is not a number (the digit 'h' is not one of radix 10)
mov eax, 0b2
  nasm: error: expression syntax error
  reader: '0b2' is not a number (the digit '2' is not one of radix 2)
mov eax, 9q
  nasm: error: expression syntax error
  reader: '9q' is not a number (the digit '9' is not one of radix 8)
mov eax, 1e3
  nasm: error: expression syntax error
  reader: '1e3' is not a number (the digit 'e' is not one of radix 10)
bt al, 3
  nasm: error: invalid combination of opcode and operands
  reader: 'bt' has no 8-bit form
vpand zmm0, zmm1, zmm2
  nasm: error: invalid combination of opcode and operands
  reader: 'vpand' (VEX only) takes xmm0..xmm15 and ymm0..ymm15, not zmm0
paddd [rax], xmm0
  nasm: error: invalid combination of opcode and operands
  reader: the destination of 'paddd' is a register
movdqa xmm16, xmm1
  nasm: error: this use of registers 16-31 not supported for this instruction
  reader: 'movdqa' takes xmm0..xmm15, not xmm16
lea rax, [rax-rbx]
  nasm: assertion i == -1 || s > 0 failed in mref_set_optype at asm/parser.c:283
  reader: a register cannot be subtracted in an address
call short L
  nasm: error: invalid combination of opcode and operands
  reader: 'short' does not apply to 'call'
jmp dword [rax]
  nasm: error: instruction not supported in 64-bit mode
  reader: 'jmp' through memory takes a qword in 64-bit mode, not 'dword'
vmovdqu zmm0, [rax]
  nasm: error: invalid combination of opcode and operands
  reader: 'vmovdqu' (VEX only) takes xmm0..xmm15 and ymm0..ymm15, not zmm0
lea rax, [rel far]
  nasm: error: invalid size specification in effective address
  reader: 'far' is a nasm keyword, not a label
-/
#guard_msgs in
run_meta do logInfo (← rejectReport "nasm-refuses" (· == "error"))
/--
info: reader-refuses: the reader refuses all 44 lines
inc [rax]
  nasm: assembles it
  reader: the operation size of 'inc' is not specified: write byte, word, dword or qword on the memory operand
add [rax], 1
  nasm: assembles it
  reader: the operation size of 'add' is not specified: write byte, word, dword or qword on the memory operand
mov [rax], 1
  nasm: assembles it
  reader: the operation size of 'mov' is not specified: write byte, word, dword or qword on the memory operand
push [rax]
  nasm: assembles it
  reader: the operation size of 'push' is not specified: write byte, word, dword or qword on the memory operand
pop [rax]
  nasm: assembles it
  reader: the operation size of 'pop' is not specified: write byte, word, dword or qword on the memory operand
bt [rax], 3
  nasm: assembles it
  reader: the operation size of 'bt' is not specified: write byte, word, dword or qword on the memory operand
test [rax], 1
  nasm: assembles it
  reader: the operation size of 'test' is not specified: write byte, word, dword or qword on the memory operand
neg [rax]
  nasm: assembles it
  reader: the operation size of 'neg' is not specified: write byte, word, dword or qword on the memory operand
shl [rax], 1
  nasm: assembles it
  reader: the operation size of 'shl' is not specified: write byte, word, dword or qword on the memory operand
add rax, 0x80000000
  nasm: warning: signed dword exceeds bounds [-w+number-overflow]
  reader: the immediate 2147483648 does not fit the sign-extended 32 bits of a 64-bit operation
and rax, 0xffffffff
  nasm: warning: signed dword exceeds bounds [-w+number-overflow]
  reader: the immediate 4294967295 does not fit the sign-extended 32 bits of a 64-bit operation
add eax, 0x100000000
  nasm: warning: dword exceeds bounds [-w+number-overflow]
  reader: the immediate 4294967296 does not fit 32 bits
add al, 256
  nasm: warning: byte exceeds bounds [-w+number-overflow]
  reader: the immediate 256 does not fit 8 bits
add al, -129
  nasm: assembles it
  reader: the immediate -129 does not fit 8 bits
shl rax, 256
  nasm: warning: unsigned byte exceeds bounds [-w+number-overflow]
  reader: the immediate 256 does not fit an unsigned byte
pshufd xmm0, xmm1, 256
  nasm: warning: byte exceeds bounds [-w+number-overflow]
  reader: the immediate 256 does not fit 8 bits
mov qword [rax], 0x80000000
  nasm: warning: signed dword exceeds bounds [-w+number-overflow]
  reader: the immediate 2147483648 does not fit the sign-extended 32 bits of a 64-bit operation
mov rax, [rel 0]
  nasm: warning: absolute address can not be RIP-relative [-w+ea-absolute]
  reader: 'rel' on a number: nasm reads it as an absolute address (with a warning); write [abs ...]
mov rax, [0]
  nasm: warning: absolute address can not be RIP-relative [-w+ea-absolute]
  reader: a number under 'default rel': nasm reads it as an absolute address (with a warning); write [abs ...]
lea rax, [rel L+rbx]
  nasm: warning: indirect address displacements cannot be RIP-relative [-w+other]
  reader: 'rel' beside a register: nasm ignores it (with a warning); remove it
lea rax, [rax+rsp]
  nasm: assembles it
  reader: rsp cannot be an index register (nasm swaps it with the base): write [rsp + ...] with rsp unscaled first
lea rax, [rsp*1]
  nasm: assembles it
  reader: rsp cannot be an index register (nasm swaps it with the base): write [rsp + ...] with rsp unscaled first
lea rax, [rbx*3]
  nasm: assembles it
  reader: the scale 3: nasm writes r*3 as r + r*2, and Kraken's scales are 1, 2, 4, 8: write that
movzx rax, eax
  nasm: assembles it
  reader: movzx from 32 bits: nasm 3 assembles it as a 32-bit mov (nasm 2 refuses it); write mov r32, r/m32
bswap ax
  nasm: assembles it
  reader: bswap of a 16-bit register is undefined (nasm -Ox writes xchg of its two bytes, -O0 refuses it)
sete eax
  nasm: assembles it
  reader: 'sete' takes an 8-bit operand (nasm assembles 32 bits as an APX instruction, which Kraken does not have)
ret 8
  nasm: assembles it
  reader: Kraken has no 'ret' with an immediate
movsd xmm0, xmm1
  nasm: assembles it
  reader: 'movsd' with operands is not the string instruction (Kraken has no SSE 'movsd')
pextrb rax, xmm0, 1
  nasm: assembles it
  reader: the general-purpose register of 'pextrb' is a 32-bit register
pcmpestri xmm0, xmm1, 0
  nasm: assembles it
  reader: 'pcmpestri' is not an instruction of Kraken's syntax
lock add [rax], eax
  nasm: assembles it
  reader: the prefix 'lock' is not supported (Kraken's syntax has rep and a 32-bit address size only)
syscall
  nasm: assembles it
  reader: 'syscall' is not an instruction of Kraken's syntax
mov eax, $0f
  nasm: warning: $ prefix for hexadecimal is deprecated [-w+number-deprecated-hex]
  reader: '$' as a hex prefix is deprecated in nasm and not supported: write 0x0f
mov rax, 18446744073709551616
  nasm: warning: numeric constant 18446744073709551616 does not fit in 64 bits [-w+number-overflow]
  reader: the number 18446744073709551616 does not fit 64 bits
jmp L+8
  nasm: assembles it
  reader: the target of 'jmp' must be a label (Kraken's targets are labels, not addresses)
mov rax, $
  nasm: assembles it
  reader: '$' and '$$' (positions) have no Kraken meaning
times 2 nop
  nasm: assembles it
  reader: 'times' is not supported: write the lines out
x equ 3
  nasm: assembles it
  reader: 'equ' is not supported: write the number
repe movsb
  nasm: assembles it
  reader: the prefix 'repe' is not supported (Kraken's syntax has rep and a 32-bit address size only)
inc rax, rbx
  nasm: assembles it
  reader: 'inc' takes 1 operand, not 2
mov ax, ds
  nasm: assembles it
  reader: 'ds' is a segment register in nasm, which Kraken's syntax does not have
mov rax, cr0
  nasm: assembles it
  reader: 'cr0' is a control, debug or test register in nasm, which Kraken's syntax does not have
mov rax, r16
  nasm: assembles it
  reader: 'r16' is an APX register in nasm, which Kraken's syntax does not have
mov rax, k1
  nasm: assembles it
  reader: 'k1' is an AVX-512 mask register in nasm, which Kraken's syntax does not have
-/
#guard_msgs in
run_meta do logInfo (← rejectReport "reader-refuses" (· != "error"))
/--
info: line: the reader refuses all 35 lines
%line
  nasm: error: `%line' expects a line number
  reader: '%line' takes a line number: %line N[+M] [file], with N and M in decimal
%line abc
  nasm: error: `%line' expects a line number
  reader: '%line' takes a line number: %line N[+M] [file], with N and M in decimal
%line -5
  nasm: error: `%line' expects a line number
  reader: '%line' takes a line number: %line N[+M] [file], with N and M in decimal
%line +5
  nasm: error: `%line' expects a line number
  reader: '%line' takes a line number: %line N[+M] [file], with N and M in decimal
%line+5
  nasm: error: `%line' expects a line number
  reader: '%line' takes a line number: %line N[+M] [file], with N and M in decimal
%line 5+
  nasm: error: `%line' expects a line increment
  reader: '%line N+M': M is a decimal number right after '+'
%line 5+ 1
  nasm: error: `%line' expects a line increment
  reader: '%line N+M': M is a decimal number right after '+'
%line 5+-1
  nasm: error: `%line' expects a line increment
  reader: '%line N+M': M is a decimal number right after '+'
%line 5file
  nasm: error: `%line' expects a line number
  reader: '%line 5file': N and M are written in decimal digits, and a blank stands before the file name
%line 5+0file
  nasm: error: `%line' expects a line increment
  reader: '%line 5+0file': N and M are written in decimal digits, and a blank stands before the file name
%line 5.0
  nasm: error: `%line' expects a line number
  reader: '%line 5.0': N and M are written in decimal digits, and a blank stands before the file name
%line 5e3
  nasm: error: `%line' expects a line number
  reader: '%line 5e3': N and M are written in decimal digits, and a blank stands before the file name
%line5
  nasm: error: label, instruction or prefix expected at start of line, found `%'
  reader: '%' (the preprocessor but '%line', and nasm's % and %% operators) is not supported
% line 5
  nasm: error: label, instruction or prefix expected at start of line, found `%'
  reader: '%' (the preprocessor but '%line', and nasm's % and %% operators) is not supported
#line 5
  nasm: error: `#' expects a line number
  reader: a line beginning with '#', which nasm reads as cpp's line directive ('# N "file"'): write %line N[+M] [file] (nasm's comments begin with ';')
%line 0x10
  nasm: assembles it
  reader: '%line 0x10': N and M are written in decimal digits, and a blank stands before the file name
%line 10h
  nasm: assembles it
  reader: '%line 10h': N and M are written in decimal digits, and a blank stands before the file name
%line 1_000
  nasm: assembles it
  reader: '%line 1_000': N and M are written in decimal digits, and a blank stands before the file name
%line $5
  nasm: assembles it
  reader: '%line' takes a line number: %line N[+M] [file], with N and M in decimal
%line 2147483648
  nasm: assembles it
  reader: the line number 2147483648 of '%line' is not below 2^31 (nasm keeps it in a 32-bit int)
%line 5+2147483648 f.goose
  nasm: assembles it
  reader: the increment 2147483648 of '%line' is not below 2^31 (nasm keeps it in a 32-bit int)
%line 99999999999999999999999
  nasm: warning: numeric constant 99999999999999999999999 does not fit in 64 bits [-w+number-overflow]
  reader: the line number 99999999999999999999999 of '%line' is not below 2^31 (nasm keeps it in a 32-bit int)
%line 5-1
  nasm: assembles it
  reader: '%line N-M', a negative increment, is not supported (nasm takes it): %line N[+M] [file], with N and M in decimal
%line 5 +1
  nasm: assembles it
  reader: nasm takes '+1' as the file name of '%line': write the increment right after the line number (%line N+M), or quote a name that begins with '+'
%line 5 -1
  nasm: assembles it
  reader: nasm takes '-1' as the file name of '%line': write the increment right after the line number (%line N+M), or quote a name that begins with '-'
%line 5"f.goose"
  nasm: assembles it
  reader: '%line 5"f.goose"': N and M are written in decimal digits, and a blank stands before the file name
%line 5 "abc
  nasm: warning: unterminated string (missing `"') [-w+pp-open-string]
  reader: the file name "abc of '%line' is not closed
%line 5 ''
  nasm: assembles it
  reader: the file name of '%line' is empty
%line 5 "f.goose" 1 3
  nasm: assembles it
  reader: nothing may follow the quoted file name of '%line' (nasm ignores it, as it ignores gcc's flags there)
%line 5 `f.goose`
  nasm: assembles it
  reader: backquoted strings are not supported: quote the file name of '%line' with ' or "
%line 5 a'b.goose
  nasm: warning: unterminated string (missing `'') [-w+pp-open-string]
  reader: the unquoted file name a'b.goose of '%line' holds a quote, a backquote or '%', where nasm reads a string or the preprocessor: quote the name with ' or "
%line 5 a%b.goose
  nasm: assembles it
  reader: the unquoted file name a%b.goose of '%line' holds a quote, a backquote or '%', where nasm reads a string or the preprocessor: quote the name with ' or "
%line 5 café.goose
  nasm: assembles it
  reader: only printable ASCII in a '%line' line
%line 5 f.goose\
  nasm: assembles it
  reader: the line ends in '\', which joins the next line to it in nasm, even to a comment: the reader reads one line at a time
# 5 "f.goose"
  nasm: assembles it
  reader: a line beginning with '#', which nasm reads as cpp's line directive ('# N "file"'): write %line N[+M] [file] (nasm's comments begin with ';')
-/
#guard_msgs in
run_meta do logInfo (← rejectReport "line" (fun _ => true))
