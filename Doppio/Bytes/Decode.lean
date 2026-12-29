-- Changed by Graken (Apache License 2.0, section 4(b); see NOTICE): the mandatory prefixes 66, F2 and F3, the
-- opcode maps 0F 38 and 0F 3A, VEX, and the rows of the SSE2 to SSE4.2 integer instructions, AES, PCLMULQDQ,
-- SHA, GFNI, CRC32, POPCNT, LZCNT, TZCNT, ADX, BMI1 and BMI2, and of the AVX and AVX2 forms of the vector ones
-- (with VAES and VPCLMULQDQ), after Doppio's rows; and among Doppio's rows, the rest of the shift and rotate
-- group (the rows C0, D0 and D2, and the rotates of C1, D1 and D3), movsx (0F BE, 0F BF), and the rows of the
-- allowed list's other integer instructions: inc and dec of bytes (FE), the other operations of one operand of
-- group 3 (F6 /2 to /7, F7 /5 and /7), the bit tests (0F A3, AB, B3, BB, BA), shld and shrd (0F A4, A5, AC,
-- AD), bsf (0F BC), xchg of bytes and with rax (86, 90+r), push imm32 (68), pop m64 (8F /0), mov r8, imm8
-- (B0+r), call and jmp through r/m64 (FF /2, /4), the string moves and stores with and without rep (A4, A5,
-- AA, AB), nop (90), cld (FC), std (FD) and jrcxz (E3, read as Decoded.jrcxz).
module

public import Kraken.X64.Syntax

open Kraken.X64

/-!
# The decoder: what an x86-64 processor reads from the bytes of an instruction

`decode bs` reads ONE instruction from the front of the bytes `bs` and gives it in Kraken's syntax
(`Kraken/X64/Syntax.lean`), with its length in bytes. The theorems about the bytes say that a code
section of the binary, decoded by this function instruction after instruction, is the program that the statement
about the checker's text (`Doppio/Statement/TwoCalls.lean`) is about.

**This file is trusted, and nothing proves it.** It is the claim that a processor in 64-bit mode reads these bytes
as these instructions: which operation, which operands, how many bytes. It is written from the instruction format
and the opcode map of the Intel 64 manual (volume 2, chapter 2 and appendix A) and of the AMD64 manual (volume 3),
and is meant to be read against them. It does not know the assembly text, the assembler or Kraken's parser: what it
says of some bytes depends on these bytes alone. An instruction can have a second encoding that the table does not
have (`push` of a 4-byte number, `xchg` with `rax`): those bytes are `none`. The program has none of them. (Graken:
the table now has both.)

What it covers: the opcode rows that occur in the program, and with them these families, also where a row of them does
not occur:
* the eight binary operations of `00..3F` and of `80`, `81`, `83`;
* the sixteen conditions of `70+cc`, `0F 40+cc`, `0F 80+cc` and `0F 90+cc`;
* the eight registers of `50+r`, `58+r`, `B8+r` and `0F C8+r`;
* the shifts `shl`, `shr` and `sar` in the rows `C1`, `D1`, `D3`; (Graken) and the rest of this group, group 2 of the
  opcode map: the rotates `rol`, `ror`, `rcl` and `rcr` in the same rows, and all seven in the rows `C0`, `D0` and `D2`
  of bytes, but `/6`, which Intel's map leaves blank.

(Graken) Among Doppio's rows, Graken's rows of the shift and rotate group (above) and of `movsx` (`0F BE`, `0F BF`),
which goose-goose's code uses, and those of the allowed list's other integer instructions: `inc` and `dec` of bytes
(`FE /0`, `/1`); `not`, `neg`, `mul`, `imul`, `div` and `idiv` of bytes (`F6 /2` to `/7`) and `imul` and `idiv` of
one operand (`F7 /5`, `/7`), the rest of group 3 but its `/1`, which Intel's map leaves blank; the bit tests `bt`,
`bts`, `btr` and `btc` of 16, 32 and 64 bits, by a register (`0F A3`, `AB`, `B3`, `BB`) or an immediate byte
(`0F BA /4` to `/7`); `shld` and `shrd` by an immediate byte or `cl` (`0F A4`, `A5`, `AC`, `AD`); `bsf` (`0F BC`,
beside Doppio's `bsr`); `xchg` of bytes (`86`) and of a register with `ax`, `eax` or `rax` (`90+r`), and `nop`
(`90` without REX.B); `push` of a 4-byte number (`68`), `pop` of r/m64 (`8F /0`), `mov` of an immediate byte to a
byte register (`B0+r`), `call` and `jmp` through r/m64 (`FF /2`, `/4`); `cld` (`FC`), `std` (`FD`) and `jrcxz`
(`E3`, read as `Decoded.jrcxz`, as a conditional jump is read as `Decoded.jcc`). They read the prefixes as Doppio's
do, but for the string moves and stores, `movs` and `stos` once or with `rep` (`A4`, `A5`, `AA`, `AB`), which read
`F3` themselves (`rowString`). `tools/decoder/crosscheck.py` checks them, and `lea` (`8D`) and Doppio's `87` and
`FF`, against two disassemblers, llvm-mc and GNU objdump: at every ModRM byte under 15 prefix sets, and the rows
without ModRM after every REX byte as well.

(Graken) And Graken's rows, after Doppio's, from the same manuals: the mandatory prefixes `66`, `F2` and `F3`, the
opcode maps `0F 38` and `0F 3A`, and VEX (`C4` and two bytes, `C5` and one), for the SSE2 to SSE4.2 integer
instructions, AES, PCLMULQDQ, SHA, GFNI, CRC32, POPCNT, LZCNT, TZCNT, ADX, BMI1 and BMI2, and the AVX and AVX2 forms
of the vector ones (with VAES and VPCLMULQDQ). Each of these rows reads its own prefixes, VEX.W and VEX.L where the
manual fixes them, and VEX.vvvv `1111b` where the instruction has no use for it; other prefixes give `none`.

Everything else is `none`: no segment, lock or address-size prefix, no `F2` or `F3` but as the mandatory prefix of a
row of Graken's or `F3` as the `rep` of a string move or store (`rowString`), no EVEX, no opcode outside the table
below.

What an answer of `decode` means is `Decoded.interp` (`Doppio/Bytes/Meaning.lean`): Kraken's semantics of the
instruction. Two rows are of a kind of their own:
* `0F 18 /1` with a memory operand, `prefetcht0`: a hint that the memory at this address will be read soon. By it a
  processor changes no register, no flag and no byte of memory, and it raises no fault for the address; Kraken's
  semantics goes on to the next instruction and counts no access to memory.
* `0F 05`, the system call, which the six routines of `checker/start/os.s` execute. It is outside Kraken's syntax: it
  is read as `Decoded.syscall`, and no meaning is given to it.

The format, in the order of the bytes:

    [66]  [REX = 0100WRXB]  opcode (one byte, or 0F and one byte)  [ModRM = mod reg rm]  [SIB = scale index base]
    [displacement: 1 or 4 bytes]  [immediate: 1, 2, 4 or 8 bytes]

and in Graken's rows `[66] [F2 or F3]` (in either order) before REX, the maps `0F 38` and `0F 3A`, or a VEX prefix in
place of the prefixes, REX and the map bytes.

A displacement, a relative target and an immediate are little-endian and signed. Kraken's syntax holds a constant as
a 64-bit number (`ConstExpr.int64`); the decoder gives a displacement and a relative target sign-extended to 64 bits,
and an immediate sign-extended to the width of the operation and taken as a number below `2 ^ width` (Kraken's
semantics reads only the low `width` bits of an immediate: `Operand.interp`).
-/

@[expose] public section

namespace Doppio.Bytes

/-- **What the bytes of one instruction say.** -/
inductive Decoded where
  /-- An instruction of Kraken's syntax in which every constant is a number. A relative jump or call holds its
  distance from the end of the instruction (`RelRegOrMem.rel`), an operand at `disp(%rip)` its distance from the end
  of the instruction (`RegOrRip.rip`): Kraken's semantics adds the address after the instruction to both. -/
  | instr (i : Instr)
  /-- A conditional jump over `rel` bytes, counted from the end of the instruction. Kraken's syntax names the target
  of a conditional jump by a label and has no form with a number, so the decoder has this one. -/
  | jcc (cc : CondCode) (rel : Int64)
  /-- (Graken) `jrcxz` (`E3`) over `rel` bytes, counted from the end of the instruction: a jump if `rcx` is zero. As for
  a conditional jump, Kraken's syntax names its target by a label and has no form with a number. (Doppio's
  `Decoded.interp`, which Graken does not have, has no case for it.) -/
  | jrcxz (rel : Int64)
  /-- The system call `syscall` (`0F 05`): the processor enters the operating system. Kraken's syntax has no such
  instruction and its semantics no meaning for it; no instruction of a text resolves to it (`resolve`), and
  `Decoded.interp` gives it no meaning. The decoder reads it so that the bytes of a routine that makes a system call
  can be stated. -/
  | syscall
  deriving DecidableEq, Repr

/-- **The prefixes of an instruction.** -/
structure Prefixes where
  /-- The operand-size prefix `66` is there. -/
  opsize : Bool
  /-- (Graken) The prefix `F2` (`0xF2`) or `F3` (`0xF3`), or neither (`0`). Only a row that takes it as its
  mandatory prefix reads it, and the string moves and stores read `F3` as `rep`; before any other row it is
  refused. -/
  rep : Nat
  /-- A REX prefix `40..4F` is there. -/
  rex : Bool
  /-- REX.W: the operation is 64 bits wide. -/
  w : Bool
  /-- REX.R, as 8 or 0: the high bit of the register field of ModRM. -/
  r : Nat
  /-- REX.X, as 8 or 0: the high bit of the index field of SIB. -/
  x : Nat
  /-- REX.B, as 8 or 0: the high bit of the r/m field of ModRM, of the base field of SIB, of a register in the
  opcode. -/
  b : Nat

/-- The general registers by their number in an encoding. -/
def reg64 : Nat → Reg64
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx | 4 => .rsp | 5 => .rbp | 6 => .rsi | 7 => .rdi
  | 8 => .r8 | 9 => .r9 | 10 => .r10 | 11 => .r11 | 12 => .r12 | 13 => .r13 | 14 => .r14 | _ => .r15

/-- The register number `n` at the width `w`. A byte register 4..7 without a REX prefix is `ah, ch, dh, bh`; with
one it is the low byte of `rsp, rbp, rsi, rdi`. -/
def reg (p : Prefixes) : (w : Width) → Nat → Reg w
  | .W8, n =>
    if p.rex then .low (reg64 n) .W8
    else match n with
      | 4 => .ah | 5 => .ch | 6 => .dh | 7 => .bh
      | n => .low (reg64 n) .W8
  | .W16, n => .low (reg64 n) .W16
  | .W32, n => .low (reg64 n) .W32
  | .W64, n => .low (reg64 n) .W64

/-- The conditions by their number (the low four bits of the opcodes `70+cc`, `0F 40+cc`, `0F 80+cc`, `0F 90+cc`). -/
def cond : Nat → CondCode
  | 0 => .o | 1 => .no | 2 => .c | 3 => .nc | 4 => .z | 5 => .nz | 6 => .be | 7 => .a
  | 8 => .s | 9 => .ns | 10 => .p | 11 => .np | 12 => .l | 13 => .ge | 14 => .le | _ => .g

/-- The scale field of SIB: the index register counts 1, 2, 4 or 8 times (Kraken writes the factor as a width). -/
def scale : Nat → Width
  | 0 => .W8 | 1 => .W16 | 2 => .W32 | _ => .W64

/-- The width of an operation that is not a byte operation: 64 bits with REX.W, 16 with the prefix `66`, else 32. -/
def Prefixes.width (p : Prefixes) : Width :=
  if p.w then .W64 else if p.opsize then .W16 else .W32

/-- The bytes of the immediate of such an operation: 2 at 16 bits, else 4 (a 64-bit operation takes 4 bytes and
sign-extends them). -/
def Prefixes.immBytes (p : Prefixes) : Nat :=
  if p.w then 4 else if p.opsize then 2 else 4

/-- The number in the first `n` bytes of `bs`, little-endian, and the bytes after them. -/
def num : Nat → List Nat → Option (Nat × List Nat)
  | 0, bs => some (0, bs)
  | _ + 1, [] => none
  | n + 1, b :: bs => (num n bs).map fun (v, rest) => (b + 256 * v, rest)

/-- The number `v` of `n` bytes read as signed, modulo `2 ^ bits` (sign-extended to `bits` bits). -/
def signed (n bits v : Nat) : Nat :=
  if v < 2 ^ (8 * n - 1) then v else v + 2 ^ bits - 2 ^ (8 * n)

/-- A signed number of `n` bytes as a 64-bit number: a displacement or a relative target. -/
def rel (n : Nat) (bs : List Nat) : Option (Int64 × List Nat) :=
  (num n bs).map fun (v, rest) => (Int64.ofNat (signed n 64 v), rest)

/-- An immediate of `n` bytes of an operation of the width `w`. -/
def imm (n : Nat) (w : Width) (bs : List Nat) : Option (ConstExpr × List Nat) :=
  (num n bs).map fun (v, rest) => (.int64 (Int64.ofNat (signed n w.bits v)), rest)

/-- The r/m operand of ModRM: a register number or a memory operand. -/
inductive RM where
  | reg (n : Nat)
  | mem (a : AddrExpr)

/-- The r/m operand at the width `w`. -/
def rmAt (p : Prefixes) (w : Width) : RM → RegOrMem w
  | .reg n => .reg (reg p w n)
  | .mem a => .mem a

/-- **ModRM, with its SIB byte and its displacement**: the register field (with REX.R) and the r/m operand.

`mod = 3`: the r/m operand is the register `rm` (with REX.B). Otherwise it is a memory operand:
* `rm = 4`: a SIB byte follows. Its index (with REX.X) is no index when it is 4; its base (with REX.B) is the base
  register, except that base 5 with `mod = 0` is no base and a 4-byte displacement;
* `rm = 5` with `mod = 0`: a 4-byte displacement from the address after the instruction (`disp(%rip)`);
* else the base register `rm` (with REX.B);
and after a base register `mod` gives the displacement: 0 none, 1 one byte, 2 four bytes. -/
def modrm (p : Prefixes) : List Nat → Option (Nat × RM × List Nat)
  | [] => none
  | m :: bs =>
    let mod := m / 64
    let r := m / 8 % 8 + p.r
    let rm := m % 8
    let mem (base : Option RegOrRip) (idx : Option AddrIndex) (n : Nat) (bs : List Nat) :=
      (rel n bs).map fun (d, rest) => (r, RM.mem ⟨base, idx, .int64 d⟩, rest)
    let dispBytes := if mod = 0 then 0 else if mod = 1 then 1 else 4
    if mod = 3 then some (r, .reg (rm + p.b), bs)
    else if rm = 4 then
      match bs with
      | [] => none
      | s :: bs =>
        let index := s / 8 % 8 + p.x
        let idx := if index = 4 then none else some ⟨reg64 index, scale (s / 64)⟩
        if s % 8 = 5 ∧ mod = 0 then mem none idx 4 bs
        else mem (some (.reg (reg64 (s % 8 + p.b)))) idx dispBytes bs
    else if rm = 5 ∧ mod = 0 then mem (some .rip) none 4 bs
    else mem (some (.reg (reg64 (rm + p.b)))) none dispBytes bs

/-- A decoded instruction and the bytes after it. -/
abbrev Out := Option (Decoded × List Nat)

/-- The instruction `op` of the width `w`, in 64-bit mode (64-bit addresses). -/
def ok {w : Width} (op : Operation w) (rest : List Nat) : Out :=
  some (.instr (.regular .W64 w op), rest)

/-- The eight binary operations by their number: bits 3..5 of the opcodes `00..3F`, the register field of
`80`, `81`, `83`. -/
def binop {w : Width} : Nat → RegOrMem w → Operand w → Operation w
  | 0 => .add | 1 => .or | 2 => .adc | 3 => .sbb | 4 => .and | 5 => .sub | 6 => .xor | _ => .cmp

/-- The shifts by the register field of `C1`, `D1`, `D3`. (Graken) The shifts and rotates of group 2, by the register
field of `C0`, `C1`, `D0`, `D1`, `D2`, `D3`: `/0 rol`, `/1 ror`, `/2 rcl`, `/3 rcr` beside Doppio's `/4 shl`, `/5 shr`,
`/7 sar`. `/6` is blank in Intel's map (AMD's has a second `shl` there, which GNU objdump follows and llvm-mc
refuses), and no row reads it. -/
def shift {w : Width} : Nat → Option (RegOrMem w → ShiftCountExpr → Operation w)
  | 0 => some .rol | 1 => some .ror | 2 => some .rcl | 3 => some .rcr
  | 4 => some .shl | 5 => some .shr | 7 => some .sar | _ => none

/-- **The opcode map, one-byte opcodes.** `E` is the r/m operand, `G` the register of the register field, `I` an
immediate, `v` the width `Prefixes.width`, `b` a byte, `/n` the register field as part of the opcode. -/
def row (p : Prefixes) (op : Nat) (bs : List Nat) : Out :=
  let v := p.width
  if op < 0x40 then
    let k := op / 8
    match op % 8 with
    -- 00+8k  op Eb, Gb
    | 0 => (modrm p bs).bind fun (r, m, rest) => ok (binop k (rmAt p .W8 m) (.regOrMem (.reg (reg p .W8 r)))) rest
    -- 01+8k  op Ev, Gv
    | 1 => (modrm p bs).bind fun (r, m, rest) => ok (binop k (rmAt p v m) (.regOrMem (.reg (reg p v r)))) rest
    -- 02+8k  op Gb, Eb
    | 2 => (modrm p bs).bind fun (r, m, rest) => ok (binop k (.reg (reg p .W8 r)) (.regOrMem (rmAt p .W8 m))) rest
    -- 03+8k  op Gv, Ev
    | 3 => (modrm p bs).bind fun (r, m, rest) => ok (binop k (.reg (reg p v r)) (.regOrMem (rmAt p v m))) rest
    -- 04+8k  op al, Ib
    | 4 => (imm 1 .W8 bs).bind fun (i, rest) => ok (binop k (.reg (reg p .W8 0)) (.imm i)) rest
    -- 05+8k  op ax/eax/rax, Iz
    | 5 => (imm p.immBytes v bs).bind fun (i, rest) => ok (binop k (.reg (reg p v 0)) (.imm i)) rest
    | _ => none
  -- 50+r  push r64        58+r  pop r64
  else if 0x50 ≤ op ∧ op < 0x58 then ok (.push (.regOrMem (.reg (reg p .W64 (op - 0x50 + p.b))))) bs
  else if 0x58 ≤ op ∧ op < 0x60 then ok (.pop (.reg (reg p .W64 (op - 0x58 + p.b)))) bs
  -- 70+cc  jcc rel8
  else if 0x70 ≤ op ∧ op < 0x80 then (rel 1 bs).map fun (d, rest) => (.jcc (cond (op - 0x70)) d, rest)
  -- (Graken) 90+r  xchg r, ax/eax/rax: 91 to 97, and 90 with REX.B (r8), the register of the opcode first, as Doppio's
  -- 87 puts its r/m operand first. 90 without REX.B is nop: Intel's alias of nop also with REX.W, and not
  -- `xchg eax, eax`, whose 32 bits would clear the upper half of rax (that is `87 C0`). `66 90` falls to Doppio's test
  -- of 66 (llvm-mc reads nop, GNU objdump `xchg %ax,%ax`) and `F3 90`, pause, to its test of F3.
  else if 0x90 ≤ op ∧ op < 0x98 then
    if op = 0x90 ∧ p.b = 0 then ok (w := .W64) .nop bs
    else ok (.xchg (.reg (reg p v (op - 0x90 + p.b))) (reg p v 0)) bs
  -- (Graken) B0+r  mov r8, Ib
  else if 0xB0 ≤ op ∧ op < 0xB8 then
    (imm 1 .W8 bs).bind fun (i, rest) => ok (.mov (.reg (reg p .W8 (op - 0xB0 + p.b))) (.imm i)) rest
  -- B8+r  mov r, Iv (an immediate of the full width: 8 bytes at 64 bits)
  else if 0xB8 ≤ op ∧ op < 0xC0 then
    (imm v.bytes v bs).bind fun (i, rest) => ok (.mov (.reg (reg p v (op - 0xB8 + p.b))) (.imm i)) rest
  else match op with
  -- 63  movsxd Gq, Ed (with REX.W: the 32 bits of Ed, sign-extended to 64; without REX.W not in the table)
  | 0x63 => if p.w then (modrm p bs).bind fun (r, m, rest) =>
      ok (w := .W64) (.movsx (.reg (reg p .W64 r)) (rmAt p .W32 m)) rest else none
  -- 69  imul Gv, Ev, Iz        6B  imul Gv, Ev, Ib
  | 0x69 => (modrm p bs).bind fun (r, m, rest) => (imm p.immBytes v rest).bind fun (i, rest) =>
      ok (.imul (some (.reg (reg p v r))) (rmAt p v m) (.imm i)) rest
  | 0x6B => (modrm p bs).bind fun (r, m, rest) => (imm 1 v rest).bind fun (i, rest) =>
      ok (.imul (some (.reg (reg p v r))) (rmAt p v m) (.imm i)) rest
  -- (Graken) 68  push Iz (4 bytes, sign-extended to 64 bits; `66 68`, a push of 16 bits, falls to Doppio's test of 66)
  | 0x68 => (imm 4 .W64 bs).bind fun (i, rest) => ok (w := .W64) (.push (.imm i)) rest
  -- 6A  push Ib
  | 0x6A => (imm 1 .W64 bs).bind fun (i, rest) => ok (w := .W64) (.push (.imm i)) rest
  -- 80 /k  op Eb, Ib        81 /k  op Ev, Iz        83 /k  op Ev, Ib
  | 0x80 => (modrm p bs).bind fun (k, m, rest) => (imm 1 .W8 rest).bind fun (i, rest) =>
      ok (binop (k % 8) (rmAt p .W8 m) (.imm i)) rest
  | 0x81 => (modrm p bs).bind fun (k, m, rest) => (imm p.immBytes v rest).bind fun (i, rest) =>
      ok (binop (k % 8) (rmAt p v m) (.imm i)) rest
  | 0x83 => (modrm p bs).bind fun (k, m, rest) => (imm 1 v rest).bind fun (i, rest) =>
      ok (binop (k % 8) (rmAt p v m) (.imm i)) rest
  -- 84  test Eb, Gb        85  test Ev, Gv
  | 0x84 => (modrm p bs).bind fun (r, m, rest) => ok (.test (rmAt p .W8 m) (.regOrMem (.reg (reg p .W8 r)))) rest
  | 0x85 => (modrm p bs).bind fun (r, m, rest) => ok (.test (rmAt p v m) (.regOrMem (.reg (reg p v r)))) rest
  -- (Graken) 86  xchg Eb, Gb (the r/m operand first, as in 87)
  | 0x86 => (modrm p bs).bind fun (r, m, rest) => ok (.xchg (rmAt p .W8 m) (reg p .W8 r)) rest
  -- 87  xchg Ev, Gv
  | 0x87 => (modrm p bs).bind fun (r, m, rest) => ok (.xchg (rmAt p v m) (reg p v r)) rest
  -- 88  mov Eb, Gb        89  mov Ev, Gv        8A  mov Gb, Eb        8B  mov Gv, Ev
  | 0x88 => (modrm p bs).bind fun (r, m, rest) => ok (.mov (rmAt p .W8 m) (.regOrMem (.reg (reg p .W8 r)))) rest
  | 0x89 => (modrm p bs).bind fun (r, m, rest) => ok (.mov (rmAt p v m) (.regOrMem (.reg (reg p v r)))) rest
  | 0x8A => (modrm p bs).bind fun (r, m, rest) => ok (.mov (.reg (reg p .W8 r)) (.regOrMem (rmAt p .W8 m))) rest
  | 0x8B => (modrm p bs).bind fun (r, m, rest) => ok (.mov (.reg (reg p v r)) (.regOrMem (rmAt p v m))) rest
  -- 8D  lea Gv, M
  | 0x8D => (modrm p bs).bind fun (r, m, rest) =>
      match m with
      | .mem a => ok (.lea (reg p v r) a) rest
      | .reg _ => none
  -- (Graken) 8F /0  pop Ev (64 bits wide without REX.W; /1 to /7 are blank in Intel's map, and AMD's XOP there)
  | 0x8F => (modrm p bs).bind fun (k, m, rest) =>
      if k % 8 = 0 then ok (.pop (rmAt p .W64 m)) rest else none
  -- A8  test al, Ib        A9  test ax/eax/rax, Iz
  | 0xA8 => (imm 1 .W8 bs).bind fun (i, rest) => ok (.test (.reg (reg p .W8 0)) (.imm i)) rest
  | 0xA9 => (imm p.immBytes v bs).bind fun (i, rest) => ok (.test (.reg (reg p v 0)) (.imm i)) rest
  -- C1 /k  shift Ev, Ib        D1 /k  shift Ev, 1        D3 /k  shift Ev, cl
  | 0xC1 => (modrm p bs).bind fun (k, m, rest) => (imm 1 .W8 rest).bind fun (i, rest) =>
      (shift (k % 8)).bind fun f => ok (f (rmAt p v m) (.imm8 i)) rest
  | 0xD1 => (modrm p bs).bind fun (k, m, rest) =>
      (shift (k % 8)).bind fun f => ok (f (rmAt p v m) (.imm8 (.int64 1))) rest
  | 0xD3 => (modrm p bs).bind fun (k, m, rest) =>
      (shift (k % 8)).bind fun f => ok (f (rmAt p v m) .cl) rest
  -- (Graken) C0 /k  shift Eb, Ib        D0 /k  shift Eb, 1        D2 /k  shift Eb, cl
  | 0xC0 => (modrm p bs).bind fun (k, m, rest) => (imm 1 .W8 rest).bind fun (i, rest) =>
      (shift (k % 8)).bind fun f => ok (f (rmAt p .W8 m) (.imm8 i)) rest
  | 0xD0 => (modrm p bs).bind fun (k, m, rest) =>
      (shift (k % 8)).bind fun f => ok (f (rmAt p .W8 m) (.imm8 (.int64 1))) rest
  | 0xD2 => (modrm p bs).bind fun (k, m, rest) =>
      (shift (k % 8)).bind fun f => ok (f (rmAt p .W8 m) .cl) rest
  -- C3  ret
  | 0xC3 => ok (w := .W64) .ret bs
  -- C6 /0  mov Eb, Ib        C7 /0  mov Ev, Iz
  | 0xC6 => (modrm p bs).bind fun (k, m, rest) => (imm 1 .W8 rest).bind fun (i, rest) =>
      if k % 8 = 0 then ok (.mov (rmAt p .W8 m) (.imm i)) rest else none
  | 0xC7 => (modrm p bs).bind fun (k, m, rest) => (imm p.immBytes v rest).bind fun (i, rest) =>
      if k % 8 = 0 then ok (.mov (rmAt p v m) (.imm i)) rest else none
  -- (Graken) E3  jrcxz rel8 (`67 E3` would be jecxz; 67 is no prefix `decode` reads)
  | 0xE3 => (rel 1 bs).map fun (d, rest) => (.jrcxz d, rest)
  -- E8  call rel32        E9  jmp rel32        EB  jmp rel8
  | 0xE8 => (rel 4 bs).bind fun (d, rest) => ok (w := .W64) (.call (.rel (.int64 d))) rest
  | 0xE9 => (rel 4 bs).bind fun (d, rest) => ok (w := .W64) (.jmp (.rel (.int64 d))) rest
  | 0xEB => (rel 1 bs).bind fun (d, rest) => ok (w := .W64) (.jmp (.rel (.int64 d))) rest
  -- F6 /0  test Eb, Ib        (Graken) /2  not Eb        /3  neg Eb        /4  mul Eb        /5  imul Eb
  -- /6  div Eb        /7  idiv Eb (/1 is blank in Intel's map; AMD's has a second test there)
  | 0xF6 => (modrm p bs).bind fun (k, m, rest) =>
      match k % 8 with
      | 0 => (imm 1 .W8 rest).bind fun (i, rest) => ok (.test (rmAt p .W8 m) (.imm i)) rest
      | 2 => ok (.not (rmAt p .W8 m)) rest
      | 3 => ok (.neg (rmAt p .W8 m)) rest
      | 4 => ok (.mul (rmAt p .W8 m)) rest
      | 5 => ok (.imul1 (rmAt p .W8 m)) rest
      | 6 => ok (.div (rmAt p .W8 m)) rest
      | 7 => ok (.idiv (rmAt p .W8 m)) rest
      | _ => none
  -- F7 /0  test Ev, Iz        /2  not Ev        /3  neg Ev        /4  mul Ev        /6  div Ev
  -- (Graken) /5  imul Ev        /7  idiv Ev (/1 as in F6)
  | 0xF7 => (modrm p bs).bind fun (k, m, rest) =>
      match k % 8 with
      | 0 => (imm p.immBytes v rest).bind fun (i, rest) => ok (.test (rmAt p v m) (.imm i)) rest
      | 2 => ok (.not (rmAt p v m)) rest
      | 3 => ok (.neg (rmAt p v m)) rest
      | 4 => ok (.mul (rmAt p v m)) rest
      | 6 => ok (.div (rmAt p v m)) rest
      | 5 => ok (.imul1 (rmAt p v m)) rest
      | 7 => ok (.idiv (rmAt p v m)) rest
      | _ => none
  -- (Graken) FC  cld        FD  std
  | 0xFC => ok (w := .W64) .cld bs
  | 0xFD => ok (w := .W64) .std bs
  -- (Graken) FE /0  inc Eb        /1  dec Eb  (/2 to /7 are blank in Intel's map)
  | 0xFE => (modrm p bs).bind fun (k, m, rest) =>
      match k % 8 with
      | 0 => ok (.inc (rmAt p .W8 m)) rest
      | 1 => ok (.dec (rmAt p .W8 m)) rest
      | _ => none
  -- FF /0  inc Ev        /1  dec Ev        /6  push Ev (64 bits wide without REX.W)
  -- (Graken) /2  call Ev        /4  jmp Ev, through a 64-bit register or memory (with 66 an AMD processor would take a
  -- 16-bit target and an Intel one ignores it: Doppio's test of 66 refuses it); /3 and /5, the far forms, stay unread
  | 0xFF => (modrm p bs).bind fun (k, m, rest) =>
      let target : RelRegOrMem := match m with
        | .reg n => .reg (reg p .W64 n)
        | .mem a => .mem a
      match k % 8 with
      | 0 => ok (.inc (rmAt p v m)) rest
      | 1 => ok (.dec (rmAt p v m)) rest
      | 6 => ok (.push (.regOrMem (rmAt p .W64 m))) rest
      | 2 => ok (w := .W64) (.call target) rest
      | 4 => ok (w := .W64) (.jmp target) rest
      | _ => none
  | _ => none

/-- (Graken) **The string moves and stores**, once or with `F3` (`rep`): `A4` `movsb`, `A5` `movsw`, `movsd`, `movsq`,
`AA` `stosb`, `AB` `stosw`, `stosd`, `stosq`, at 64-bit addresses (`67`, which would make them 32-bit, is no prefix
that `decode` reads). These rows read the prefixes themselves (`decode` tries them before `row`): `66` as Doppio's
rows read it, only before a move or store of 16 bits; `F3` as `rep`; and `F2` before none of them (Intel's `repne` is
for `cmps` and `scas`). -/
def rowString (p : Prefixes) (op : Nat) (bs : List Nat) : Out :=
  let rep := p.rep == 0xF3
  if p.rep == 0xF2 then none else
  match op with
  | 0xA4 => if p.opsize then none else ok (w := .W8) (.movs rep) bs
  | 0xA5 => if p.opsize && p.w then none else ok (w := p.width) (.movs rep) bs
  | 0xAA => if p.opsize then none else ok (w := .W8) (.stos rep) bs
  | 0xAB => if p.opsize && p.w then none else ok (w := p.width) (.stos rep) bs
  | _ => none

/-- **The opcode map, two-byte opcodes `0F op`.** -/
def row0F (p : Prefixes) (op : Nat) (bs : List Nat) : Out :=
  let v := p.width
  -- 0F 40+cc  cmovcc Gv, Ev
  if 0x40 ≤ op ∧ op < 0x50 then
    (modrm p bs).bind fun (r, m, rest) => ok (.cmovcc (cond (op - 0x40)) (reg p v r) (rmAt p v m)) rest
  -- 0F 80+cc  jcc rel32
  else if 0x80 ≤ op ∧ op < 0x90 then (rel 4 bs).map fun (d, rest) => (.jcc (cond (op - 0x80)) d, rest)
  -- 0F 90+cc  setcc Eb
  else if 0x90 ≤ op ∧ op < 0xA0 then
    (modrm p bs).bind fun (_, m, rest) => ok (.setcc (cond (op - 0x90)) (rmAt p .W8 m)) rest
  -- 0F C8+r  bswap r
  else if 0xC8 ≤ op ∧ op < 0xD0 then ok (.bswap (reg p v (op - 0xC8 + p.b))) bs
  else match op with
  -- 0F 05  syscall
  | 0x05 => some (.syscall, bs)
  -- 0F 18 /1  prefetcht0 M (a memory operand, of no width; Kraken writes the instruction with the width 64)
  | 0x18 => (modrm p bs).bind fun (k, m, rest) =>
      match m with
      | .mem a => if k % 8 = 1 then ok (w := .W64) (.prefetch .t0 a) rest else none
      | .reg _ => none
  -- (Graken) 0F A3  bt Ev, Gv        0F AB  bts Ev, Gv        0F B3  btr Ev, Gv        0F BB  btc Ev, Gv
  | 0xA3 => (modrm p bs).bind fun (r, m, rest) => ok (.bt (rmAt p v m) (.regOrMem (.reg (reg p v r)))) rest
  | 0xAB => (modrm p bs).bind fun (r, m, rest) => ok (.bts (rmAt p v m) (.regOrMem (.reg (reg p v r)))) rest
  | 0xB3 => (modrm p bs).bind fun (r, m, rest) => ok (.btr (rmAt p v m) (.regOrMem (.reg (reg p v r)))) rest
  | 0xBB => (modrm p bs).bind fun (r, m, rest) => ok (.btc (rmAt p v m) (.regOrMem (.reg (reg p v r)))) rest
  -- (Graken) 0F BA /4  bt Ev, Ib        /5  bts Ev, Ib        /6  btr Ev, Ib        /7  btc Ev, Ib (/0 to /3 are
  -- blank in Intel's map). The immediate is a byte, `0..255`: the processor takes the bit offset modulo the width, and
  -- so does Kraken's semantics (`bitTest`)
  | 0xBA => (modrm p bs).bind fun (k, m, rest) => (imm 1 .W8 rest).bind fun (i, rest) =>
      match k % 8 with
      | 4 => ok (.bt (rmAt p v m) (.imm i)) rest
      | 5 => ok (.bts (rmAt p v m) (.imm i)) rest
      | 6 => ok (.btr (rmAt p v m) (.imm i)) rest
      | 7 => ok (.btc (rmAt p v m) (.imm i)) rest
      | _ => none
  -- (Graken) 0F A4  shld Ev, Gv, Ib        0F A5  shld Ev, Gv, cl        0F AC  shrd Ev, Gv, Ib
  -- 0F AD  shrd Ev, Gv, cl
  | 0xA4 => (modrm p bs).bind fun (r, m, rest) => (imm 1 .W8 rest).bind fun (i, rest) =>
      ok (.shld (rmAt p v m) (reg p v r) (.imm8 i)) rest
  | 0xA5 => (modrm p bs).bind fun (r, m, rest) => ok (.shld (rmAt p v m) (reg p v r) .cl) rest
  | 0xAC => (modrm p bs).bind fun (r, m, rest) => (imm 1 .W8 rest).bind fun (i, rest) =>
      ok (.shrd (rmAt p v m) (reg p v r) (.imm8 i)) rest
  | 0xAD => (modrm p bs).bind fun (r, m, rest) => ok (.shrd (rmAt p v m) (reg p v r) .cl) rest
  -- 0F AF  imul Gv, Ev
  | 0xAF => (modrm p bs).bind fun (r, m, rest) => ok (.imul none (.reg (reg p v r)) (.regOrMem (rmAt p v m))) rest
  -- 0F B6  movzx Gv, Eb        0F B7  movzx Gv, Ew
  | 0xB6 => (modrm p bs).bind fun (r, m, rest) => ok (.movzx (.reg (reg p v r)) (rmAt p .W8 m)) rest
  | 0xB7 => (modrm p bs).bind fun (r, m, rest) => ok (.movzx (.reg (reg p v r)) (rmAt p .W16 m)) rest
  -- (Graken) 0F BE  movsx Gv, Eb        0F BF  movsx Gv, Ew, Gv of 32 or 64 bits (`66 0F BF`, a word to a word, is
  -- not in the manuals' tables, nor in Kraken's syntax, whose `movsx` widens)
  | 0xBE => (modrm p bs).bind fun (r, m, rest) => ok (.movsx (.reg (reg p v r)) (rmAt p .W8 m)) rest
  | 0xBF => if p.opsize then none else
      (modrm p bs).bind fun (r, m, rest) => ok (.movsx (.reg (reg p v r)) (rmAt p .W16 m)) rest
  -- (Graken) 0F BC  bsf Gv, Ev (`F3 0F BC`, tzcnt, is a row of `sse0F`, which `decode` tries first)
  | 0xBC => (modrm p bs).bind fun (r, m, rest) => ok (.bsf (reg p v r) (rmAt p v m)) rest
  -- 0F BD  bsr Gv, Ev
  | 0xBD => (modrm p bs).bind fun (r, m, rest) => ok (.bsr (reg p v r) (rmAt p v m)) rest
  | _ => none

/-! ## Graken: vector registers, the maps 0F 38 and 0F 3A, VEX

The rows below are Graken's. Each reads its own prefixes: the mandatory prefix of an SSE row (`66`, `F2` or
`F3`, which is then not an operand-size or repeat prefix), REX.W where it picks a 64-bit form and nowhere
else, and VEX's fields. A row that does not find the prefixes it asks for gives `none`. -/

/-- The vector registers by their number in an encoding (ModRM.reg with REX.R, ModRM.rm with REX.B, VEX.vvvv). -/
def regMm : Nat → RegMm
  | 0 => .mm0 | 1 => .mm1 | 2 => .mm2 | 3 => .mm3 | 4 => .mm4 | 5 => .mm5 | 6 => .mm6 | 7 => .mm7
  | 8 => .mm8 | 9 => .mm9 | 10 => .mm10 | 11 => .mm11 | 12 => .mm12 | 13 => .mm13 | 14 => .mm14 | _ => .mm15

/-- The vector register number `n` at the width `w` (xmm or ymm). -/
def avxReg : (w : AvxWidth) → Nat → AvxReg w
  | .W128, n => .xmm (regMm n)
  | .W256, n => .ymm (regMm n)
  | .W512, n => .zmm (regMm n)

/-- The r/m operand as a vector register or memory, at the width `w`. -/
def xrm (w : AvxWidth) : RM → AvxRegOrMem w
  | .reg n => .avx (avxReg w n)
  | .mem a => .mem a

/-- The vector instruction `op` of the width `w`, in 64-bit mode. -/
def okA {w : AvxWidth} (op : AvxOperation w) (rest : List Nat) : Out :=
  some (.instr (.avx .W64 w op), rest)

/-- An immediate byte, as the number `0..255` (Kraken's semantics reads the low byte of a vector instruction's
immediate). -/
def imm8 (bs : List Nat) : Option (ConstExpr × List Nat) := imm 1 .W8 bs

/-- A legacy SSE row with the mandatory prefix `66` and no other: no `F2`/`F3`, no REX.W. -/
def Prefixes.sse66 (p : Prefixes) : Bool := p.opsize && p.rep == 0 && !p.w

/-- A legacy SSE row with no mandatory prefix: no `66`, `F2`, `F3`, no REX.W. -/
def Prefixes.sseNP (p : Prefixes) : Bool := !p.opsize && p.rep == 0 && !p.w

/-- The width of an operation whose `66` is a mandatory prefix (`adcx`): 64 bits with REX.W, else 32. -/
def Prefixes.width32 (p : Prefixes) : Width := if p.w then .W64 else .W32

/-- An SSE instruction `op xmm1, xmm2/m128` (`xmm1` the register field), if `ok`. -/
def sseRM (ok : Bool) (mk : AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128) (p : Prefixes)
    (bs : List Nat) : Out :=
  if ok then (modrm p bs).bind fun (r, m, rest) => okA (mk (.avx (avxReg .W128 r)) (xrm .W128 m)) rest
  else none

/-- An SSE instruction `op xmm1, xmm2/m128, imm8`, if `ok`. -/
def sseRMI (ok : Bool) (mk : AvxDst .W128 → AvxRegOrMem .W128 → ConstExpr → AvxOperation .W128)
    (p : Prefixes) (bs : List Nat) : Out :=
  if ok then (modrm p bs).bind fun (r, m, rest) => (imm8 rest).bind fun (i, rest) =>
    okA (mk (.avx (avxReg .W128 r)) (xrm .W128 m) i) rest
  else none

/-- An SSE instruction `op xmm1, xmm2/m128` with lanes of `n` bits (`padd*`, ...), if `ok`. -/
def sseLane (ok : Bool) (mk : Width → AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128) (n : Width)
    (p : Prefixes) (bs : List Nat) : Out :=
  sseRM ok (mk n) p bs

/-- The shifts by an immediate of the groups `66 0F 71`, `72`, `73` (Graken): the register field picks the
shift, the r/m operand is the register shifted (a memory operand is no instruction). -/
def sseShiftGroup (p : Prefixes) (n : Width) (bs : List Nat) : Out :=
  if !p.sse66 then none else
  (modrm p bs).bind fun (k, m, rest) =>
  match m with
  | .mem _ => none
  | .reg x => (imm8 rest).bind fun (i, rest) =>
    let d : AvxDst .W128 := .avx (avxReg .W128 x)
    match k % 8, n with
    | 2, n => okA (.psrl n d (.imm8 i)) rest
    | 4, .W16 => okA (.psra .W16 d (.imm8 i)) rest
    | 4, .W32 => okA (.psra .W32 d (.imm8 i)) rest
    | 6, n => okA (.psll n d (.imm8 i)) rest
    | 3, .W64 => okA (.psrldq d i) rest
    | 7, .W64 => okA (.pslldq d i) rest
    | _, _ => none

/-- `pextr*` (map `0F 3A`): lane `i` of `n` bits of the register field's xmm register to a 32-bit register
(64 bits for `q`) or to memory. -/
def ssePextr (p : Prefixes) (n : Width) (bs : List Nat) : Out :=
  (modrm p bs).bind fun (r, m, rest) => (imm8 rest).bind fun (i, rest) =>
    let x := avxReg .W128 r
    match m, n with
    | .reg g, .W64 => okA (.pextr .W64 (.reg (reg p .W64 g)) x i) rest
    | .reg g, n => okA (.pextr n (w' := .W32) (.reg (reg p .W32 g)) x i) rest
    | .mem a, n => okA (.pextr n (w' := n) (.mem a) x i) rest

/-- `pinsr*`: lane `i` of `n` bits of the register field's xmm register from a 32-bit register (64 bits for
`q`) or from memory. -/
def ssePinsr (p : Prefixes) (n : Width) (bs : List Nat) : Out :=
  (modrm p bs).bind fun (r, m, rest) => (imm8 rest).bind fun (i, rest) =>
    let x := avxReg .W128 r
    match m, n with
    | .reg g, .W64 => okA (.pinsr .W64 x (.reg (reg p .W64 g)) i) rest
    | .reg g, n => okA (.pinsr n (w' := .W32) x (.reg (reg p .W32 g)) i) rest
    | .mem a, n => okA (.pinsr n (w' := n) x (.mem a) i) rest

/-- **The map `0F 3A`** (Graken). -/
def row0F3A (p : Prefixes) (op : Nat) (bs : List Nat) : Out :=
  match op with
  -- 66 0F 3A 0E /r ib  pblendw        66 0F 3A 0F /r ib  palignr
  | 0x0E => sseRMI p.sse66 .pblendw p bs
  | 0x0F => sseRMI p.sse66 .palignr p bs
  -- 66 0F 3A 14 /r ib  pextrb r32/m8, xmm        15  pextrw r32/m16, xmm        16  pextrd, pextrq (REX.W)
  | 0x14 => if p.sse66 then ssePextr p .W8 bs else none
  | 0x15 => if p.sse66 then ssePextr p .W16 bs else none
  | 0x16 => if p.opsize && p.rep == 0 then ssePextr p (if p.w then .W64 else .W32) bs else none
  -- 66 0F 3A 20 /r ib  pinsrb xmm, r32/m8        22  pinsrd, pinsrq (REX.W)
  | 0x20 => if p.sse66 then ssePinsr p .W8 bs else none
  | 0x22 => if p.opsize && p.rep == 0 then ssePinsr p (if p.w then .W64 else .W32) bs else none
  -- 66 0F 3A 44 /r ib  pclmulqdq xmm1, xmm2/m128, imm8
  | 0x44 => sseRMI p.sse66 .pclmulqdq p bs
  -- NP 0F 3A CC /r ib  sha1rnds4 xmm1, xmm2/m128, imm8
  | 0xCC => sseRMI p.sseNP (fun d s i => .sha1rnds4 d s i) p bs
  -- 66 0F 3A CE /r ib  gf2p8affineqb        66 0F 3A CF /r ib  gf2p8affineinvqb
  | 0xCE => sseRMI p.sse66 .gf2p8affineqb p bs
  | 0xCF => sseRMI p.sse66 .gf2p8affineinvqb p bs
  -- 66 0F 3A DF /r ib  aeskeygenassist xmm1, xmm2/m128, imm8
  | 0xDF => sseRMI p.sse66 .aeskeygenassist p bs
  | _ => none

/-- **The map `0F 38`** (Graken). -/
def row0F38 (p : Prefixes) (op : Nat) (bs : List Nat) : Out :=
  let e := p.sse66
  match op with
  -- 66 0F 38 00 /r  pshufb        10  pblendvb (xmm0 implied)        17  ptest
  | 0x00 => sseRM e .pshufb p bs
  | 0x10 => sseRM e .pblendvb p bs
  | 0x17 => sseRM e .ptest p bs
  -- 66 0F 38 20..25  pmovsxbw, bd, bq, wd, wq, dq        30..35  pmovzx
  | 0x20 => sseRM e (.pmovsx .W8 .W16) p bs
  | 0x21 => sseRM e (.pmovsx .W8 .W32) p bs
  | 0x22 => sseRM e (.pmovsx .W8 .W64) p bs
  | 0x23 => sseRM e (.pmovsx .W16 .W32) p bs
  | 0x24 => sseRM e (.pmovsx .W16 .W64) p bs
  | 0x25 => sseRM e (.pmovsx .W32 .W64) p bs
  | 0x30 => sseRM e (.pmovzx .W8 .W16) p bs
  | 0x31 => sseRM e (.pmovzx .W8 .W32) p bs
  | 0x32 => sseRM e (.pmovzx .W8 .W64) p bs
  | 0x33 => sseRM e (.pmovzx .W16 .W32) p bs
  | 0x34 => sseRM e (.pmovzx .W16 .W64) p bs
  | 0x35 => sseRM e (.pmovzx .W32 .W64) p bs
  -- 66 0F 38 29  pcmpeqq        2B  packusdw        37  pcmpgtq        40  pmulld
  | 0x29 => sseLane e .pcmpeq .W64 p bs
  | 0x2B => sseLane e .packus .W32 p bs
  | 0x37 => sseLane e .pcmpgt .W64 p bs
  | 0x40 => sseLane e .pmull .W32 p bs
  -- 66 0F 38 38..3F  pminsb, pminsd, pminuw, pminud, pmaxsb, pmaxsd, pmaxuw, pmaxud
  | 0x38 => sseLane e .pmins .W8 p bs
  | 0x39 => sseLane e .pmins .W32 p bs
  | 0x3A => sseLane e .pminu .W16 p bs
  | 0x3B => sseLane e .pminu .W32 p bs
  | 0x3C => sseLane e .pmaxs .W8 p bs
  | 0x3D => sseLane e .pmaxs .W32 p bs
  | 0x3E => sseLane e .pmaxu .W16 p bs
  | 0x3F => sseLane e .pmaxu .W32 p bs
  -- NP 0F 38 C8..CD  sha1nexte, sha1msg1, sha1msg2, sha256rnds2 (xmm0 implied), sha256msg1, sha256msg2
  | 0xC8 => sseRM p.sseNP (fun d s => .sha1nexte d s) p bs
  | 0xC9 => sseRM p.sseNP (fun d s => .sha1msg1 d s) p bs
  | 0xCA => sseRM p.sseNP (fun d s => .sha1msg2 d s) p bs
  | 0xCB => sseRM p.sseNP (fun d s => .sha256rnds2 d s) p bs
  | 0xCC => sseRM p.sseNP (fun d s => .sha256msg1 d s) p bs
  | 0xCD => sseRM p.sseNP (fun d s => .sha256msg2 d s) p bs
  -- 66 0F 38 CF /r  gf2p8mulb
  | 0xCF => sseRM p.sse66 .gf2p8mulb p bs
  -- 66 0F 38 DB..DF  aesimc, aesenc, aesenclast, aesdec, aesdeclast
  | 0xDB => sseRM p.sse66 .aesimc p bs
  | 0xDC => sseRM p.sse66 .aesenc p bs
  | 0xDD => sseRM p.sse66 .aesenclast p bs
  | 0xDE => sseRM p.sse66 .aesdec p bs
  | 0xDF => sseRM p.sse66 .aesdeclast p bs
  -- F2 0F 38 F0 /r  crc32 r32, r/m8 (r64 with REX.W)
  | 0xF0 => if !p.opsize && p.rep == 0xF2 then (modrm p bs).bind fun (r, m, rest) =>
      ok (w := p.width32) (.crc32 (reg p p.width32 r) (rmAt p .W8 m)) rest else none
  -- F2 0F 38 F1 /r  crc32 r32, r/m16 (with 66), r/m32; crc32 r64, r/m64 (REX.W)
  | 0xF1 => if p.rep == 0xF2 && !(p.opsize && p.w) then (modrm p bs).bind fun (r, m, rest) =>
      ok (w := p.width32) (.crc32 (reg p p.width32 r) (rmAt p p.width m)) rest else none
  -- 66 0F 38 F6 /r  adcx r32, r/m32 (r64 with REX.W)        F3 0F 38 F6 /r  adox
  | 0xF6 =>
    if p.opsize && p.rep == 0 then (modrm p bs).bind fun (r, m, rest) =>
      ok (.adcx (reg p p.width32 r) (rmAt p p.width32 m)) rest
    else if !p.opsize && p.rep == 0xF3 then (modrm p bs).bind fun (r, m, rest) =>
      ok (.adox (reg p p.width32 r) (rmAt p p.width32 m)) rest
    else none
  | _ => none

/-- **The SSE rows of the map `0F`** (Graken): tried before Doppio's rows of `0F`. -/
def sse0F (p : Prefixes) (op : Nat) (bs : List Nat) : Out :=
  let v := p.width
  let e := p.sse66
  -- the store forms: the r/m operand is the destination, the register field the source
  let store (ok : Bool) (mk : AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128) : Out :=
    if ok then (modrm p bs).bind fun (r, m, rest) => okA (mk (xrm .W128 m) (.avx (avxReg .W128 r))) rest else none
  match op with
  -- NP 0F 10/11  movups load/store        NP 0F 28/29  movaps load/store
  | 0x10 => sseRM p.sseNP .movups p bs
  | 0x11 => store p.sseNP .movups
  | 0x28 => sseRM p.sseNP .movaps p bs
  | 0x29 => store p.sseNP .movaps
  -- 66 0F 60..6D  punpckl, packss, pcmpgt, packus, punpckh
  | 0x60 => sseLane e .punpckl .W8 p bs
  | 0x61 => sseLane e .punpckl .W16 p bs
  | 0x62 => sseLane e .punpckl .W32 p bs
  | 0x63 => sseLane e .packss .W16 p bs
  | 0x64 => sseLane e .pcmpgt .W8 p bs
  | 0x65 => sseLane e .pcmpgt .W16 p bs
  | 0x66 => sseLane e .pcmpgt .W32 p bs
  | 0x67 => sseLane e .packus .W16 p bs
  | 0x68 => sseLane e .punpckh .W8 p bs
  | 0x69 => sseLane e .punpckh .W16 p bs
  | 0x6A => sseLane e .punpckh .W32 p bs
  | 0x6B => sseLane e .packss .W32 p bs
  | 0x6C => sseLane e .punpckl .W64 p bs
  | 0x6D => sseLane e .punpckh .W64 p bs
  -- 66 0F 6E /r  movd xmm, r/m32 (movq xmm, r/m64 with REX.W)
  | 0x6E => if p.opsize && p.rep == 0 then (modrm p bs).bind fun (r, m, rest) =>
      let x := avxReg .W128 r
      if p.w then okA (.movIn .W64 x (rmAt p .W64 m)) rest else okA (.movIn .W32 x (rmAt p .W32 m)) rest
    else none
  -- 66 0F 6F  movdqa        F3 0F 6F  movdqu  (loads)        66/F3 0F 7F  their stores
  | 0x6F => if p.rep == 0xF3 && !p.opsize && !p.w then sseRM true .movdqu p bs else sseRM e .movdqa p bs
  | 0x7F => if p.rep == 0xF3 && !p.opsize && !p.w then store true .movdqu else store e .movdqa
  -- 66 0F 70 ib  pshufd        F3 0F 70 ib  pshufhw        F2 0F 70 ib  pshuflw
  | 0x70 =>
    if p.rep == 0xF3 && !p.opsize && !p.w then sseRMI true .pshufhw p bs
    else if p.rep == 0xF2 && !p.opsize && !p.w then sseRMI true .pshuflw p bs
    else sseRMI e .pshufd p bs
  -- 66 0F 71/72/73 /n ib  the shifts by an immediate of words, dwords, quadwords (and bytes, 73 /3 /7)
  | 0x71 => sseShiftGroup p .W16 bs
  | 0x72 => sseShiftGroup p .W32 bs
  | 0x73 => sseShiftGroup p .W64 bs
  -- 66 0F 74..76  pcmpeqb, w, d
  | 0x74 => sseLane e .pcmpeq .W8 p bs
  | 0x75 => sseLane e .pcmpeq .W16 p bs
  | 0x76 => sseLane e .pcmpeq .W32 p bs
  -- 66 0F 7E /r  movd r/m32, xmm (movq r/m64 with REX.W)        F3 0F 7E /r  movq xmm, xmm/m64
  | 0x7E =>
    if p.opsize && p.rep == 0 then (modrm p bs).bind fun (r, m, rest) =>
      let x := avxReg .W128 r
      if p.w then okA (.movOut .W64 (rmAt p .W64 m) x) rest else okA (.movOut .W32 (rmAt p .W32 m) x) rest
    else if p.rep == 0xF3 && !p.opsize && !p.w then (modrm p bs).bind fun (r, m, rest) =>
      match m with
      | .reg q => okA (.movq (avxReg .W128 r) (avxReg .W128 q)) rest
      | .mem a => okA (.movIn .W64 (avxReg .W128 r) (.mem a)) rest
    else none
  -- 66 0F C4 /r ib  pinsrw xmm, r32/m16        66 0F C5 /r ib  pextrw r32, xmm
  | 0xC4 => if e then ssePinsr p .W16 bs else none
  | 0xC5 => if e then (modrm p bs).bind fun (r, m, rest) => (imm8 rest).bind fun (i, rest) =>
      match m with
      | .reg x => okA (.pextr .W16 (w' := .W32) (.reg (reg p .W32 r)) (avxReg .W128 x) i) rest
      | .mem _ => none
    else none
  -- 66 0F D1..D3  psrlw, psrld, psrlq by xmm/m128        D4  paddq        D5  pmullw
  | 0xD1 => sseRM e (fun d s => .psrl .W16 d (.regOrMem s)) p bs
  | 0xD2 => sseRM e (fun d s => .psrl .W32 d (.regOrMem s)) p bs
  | 0xD3 => sseRM e (fun d s => .psrl .W64 d (.regOrMem s)) p bs
  | 0xD4 => sseLane e .padd .W64 p bs
  | 0xD5 => sseLane e .pmull .W16 p bs
  -- 66 0F D6 /r  movq xmm/m64, xmm
  | 0xD6 => if e then (modrm p bs).bind fun (r, m, rest) =>
      match m with
      | .reg q => okA (.movq (avxReg .W128 q) (avxReg .W128 r)) rest
      | .mem a => okA (.movOut .W64 (.mem a) (avxReg .W128 r)) rest
    else none
  -- 66 0F DA  pminub        DB  pand        DE  pmaxub        DF  pandn
  | 0xDA => sseLane e .pminu .W8 p bs
  | 0xDB => sseRM e .pand p bs
  | 0xDE => sseLane e .pmaxu .W8 p bs
  | 0xDF => sseRM e .pandn p bs
  -- 66 0F E1, E2  psraw, psrad by xmm/m128        E5  pmulhw        EA  pminsw        EB  por        EE  pmaxsw
  -- EF  pxor
  | 0xE1 => sseRM e (fun d s => .psra .W16 d (.regOrMem s)) p bs
  | 0xE2 => sseRM e (fun d s => .psra .W32 d (.regOrMem s)) p bs
  | 0xE5 => sseRM e .pmulhw p bs
  | 0xEA => sseLane e .pmins .W16 p bs
  | 0xEB => sseRM e .por p bs
  | 0xEE => sseLane e .pmaxs .W16 p bs
  | 0xEF => sseRM e .pxor p bs
  -- 66 0F F1..F3  psllw, pslld, psllq by xmm/m128        F4  pmuludq        F8..FB  psub        FC..FE  padd
  | 0xF1 => sseRM e (fun d s => .psll .W16 d (.regOrMem s)) p bs
  | 0xF2 => sseRM e (fun d s => .psll .W32 d (.regOrMem s)) p bs
  | 0xF3 => sseRM e (fun d s => .psll .W64 d (.regOrMem s)) p bs
  | 0xF4 => sseRM e .pmuludq p bs
  | 0xF8 => sseLane e .psub .W8 p bs
  | 0xF9 => sseLane e .psub .W16 p bs
  | 0xFA => sseLane e .psub .W32 p bs
  | 0xFB => sseLane e .psub .W64 p bs
  | 0xFC => sseLane e .padd .W8 p bs
  | 0xFD => sseLane e .padd .W16 p bs
  | 0xFE => sseLane e .padd .W32 p bs
  -- F3 0F B8 /r  popcnt        F3 0F BC /r  tzcnt        F3 0F BD /r  lzcnt  (16 bits with 66)
  | 0xB8 => if p.rep == 0xF3 then (modrm p bs).bind fun (r, m, rest) => ok (.popcnt (reg p v r) (rmAt p v m)) rest
      else none
  | 0xBC => if p.rep == 0xF3 then (modrm p bs).bind fun (r, m, rest) => ok (.tzcnt (reg p v r) (rmAt p v m)) rest
      else none
  | 0xBD => if p.rep == 0xF3 then (modrm p bs).bind fun (r, m, rest) => ok (.lzcnt (reg p v r) (rmAt p v m)) rest
      else none
  | _ => none

/-- **VEX** (Graken): the fields of a VEX prefix. `map` is 1 for `0F`, 2 for `0F 38`, 3 for `0F 3A`; `pp` is the
implied prefix, 0 none, 1 `66`, 2 `F3`, 3 `F2`; `l` is VEX.L (256 bits when set); `v` is the register VEX.vvvv
names (stored inverted). -/
structure Vex where
  map : Nat
  pp : Nat
  l : Bool
  v : Nat

/-- The bit-manipulation rows of VEX (BMI1, BMI2; VEX.L clear, VEX.W picks 64 bits over 32): the
register field `r`, the register VEX.vvvv `x.v`, the r/m operand `m`. -/
def vexBmi (x : Vex) (p : Prefixes) (op : Nat) (bs : List Nat) : Out :=
  let v := p.width32
  if x.l then none else
  (modrm p bs).bind fun (r, m, rest) =>
  let gr := reg p v r
  let gv := reg p v x.v
  let rm := rmAt p v m
  match x.map, x.pp, op with
  -- VEX.0F38 F2  andn r, vvvv, r/m        VEX.0F38 F3 /1 /2 /3  blsr, blsmsk, blsi vvvv, r/m
  | 2, 0, 0xF2 => ok (.andn gr gv rm) rest
  | 2, 0, 0xF3 =>
    match r % 8 with
    | 1 => ok (.blsr gv rm) rest
    | 2 => ok (.blsmsk gv rm) rest
    | 3 => ok (.blsi gv rm) rest
    | _ => none
  -- VEX.0F38 F5  bzhi r, r/m, vvvv        VEX.0F38 F7  bextr r, r/m, vvvv
  | 2, 0, 0xF5 => ok (.bzhi gr rm gv) rest
  | 2, 0, 0xF7 => ok (.bextr gr rm gv) rest
  -- VEX.F2.0F38 F5  pdep r, vvvv, r/m      VEX.F3.0F38 F5  pext r, vvvv, r/m
  | 2, 3, 0xF5 => ok (.pdep gr gv rm) rest
  | 2, 2, 0xF5 => ok (.pext gr gv rm) rest
  -- VEX.F2.0F38 F6  mulx r (high), vvvv (low), r/m
  | 2, 3, 0xF6 => ok (.mulx gr gv rm) rest
  -- VEX.66.0F38 F7  shlx r, r/m, vvvv      VEX.F3.0F38 F7  sarx      VEX.F2.0F38 F7  shrx
  | 2, 1, 0xF7 => ok (.shlx gr rm gv) rest
  | 2, 2, 0xF7 => ok (.sarx gr rm gv) rest
  | 2, 3, 0xF7 => ok (.shrx gr rm gv) rest
  -- VEX.F2.0F3A F0 ib  rorx r, r/m, imm8 (VEX.vvvv unused: 1111b)
  | 3, 3, 0xF0 => if x.v = 0 then (imm 1 .W8 rest).bind fun (i, rest) => ok (.rorx gr rm i) rest else none
  | _, _, _ => none

/-- The vector width VEX.L picks: 256 bits when set. -/
def Vex.width (x : Vex) : AvxWidth := if x.l then .W256 else .W128

/-- A VEX instruction `op reg, vvvv, r/m` (`dst := f src1 src2`) at the width VEX.L picks, if `ok`. -/
def vex3 (x : Vex) (ok : Bool)
    (mk : (w : AvxWidth) → AvxDst w → AvxRegOrMem w → AvxRegOrMem w → AvxOperation w) (p : Prefixes)
    (bs : List Nat) : Out :=
  if ok then (modrm p bs).bind fun (r, m, rest) =>
    okA (mk x.width (.avx (avxReg x.width r)) (.avx (avxReg x.width x.v)) (xrm x.width m)) rest
  else none

/-- A VEX instruction `op reg, vvvv, r/m, imm8`, if `ok`. -/
def vex3i (x : Vex) (ok : Bool)
    (mk : (w : AvxWidth) → AvxDst w → AvxRegOrMem w → AvxRegOrMem w → ConstExpr → AvxOperation w)
    (p : Prefixes) (bs : List Nat) : Out :=
  if ok then (modrm p bs).bind fun (r, m, rest) => (imm8 rest).bind fun (i, rest) =>
    okA (mk x.width (.avx (avxReg x.width r)) (.avx (avxReg x.width x.v)) (xrm x.width m) i) rest
  else none

/-- A VEX instruction `op reg, r/m` that does not use VEX.vvvv (which must be `1111b`), if `ok`. -/
def vex2 (x : Vex) (ok : Bool) (mk : (w : AvxWidth) → AvxDst w → AvxRegOrMem w → AvxOperation w)
    (p : Prefixes) (bs : List Nat) : Out :=
  if ok && x.v == 0 then (modrm p bs).bind fun (r, m, rest) =>
    okA (mk x.width (.avx (avxReg x.width r)) (xrm x.width m)) rest
  else none

/-- A VEX instruction `op reg, r/m, imm8` that does not use VEX.vvvv, if `ok`. -/
def vex2i (x : Vex) (ok : Bool) (mk : (w : AvxWidth) → AvxDst w → AvxRegOrMem w → ConstExpr → AvxOperation w)
    (p : Prefixes) (bs : List Nat) : Out :=
  if ok && x.v == 0 then (modrm p bs).bind fun (r, m, rest) => (imm8 rest).bind fun (i, rest) =>
    okA (mk x.width (.avx (avxReg x.width r)) (xrm x.width m) i) rest
  else none

/-- The store form `op r/m, reg` of a VEX move (VEX.vvvv unused), if `ok`. -/
def vexStore (x : Vex) (ok : Bool) (mk : (w : AvxWidth) → AvxDst w → AvxRegOrMem w → AvxOperation w)
    (p : Prefixes) (bs : List Nat) : Out :=
  if ok && x.v == 0 then (modrm p bs).bind fun (r, m, rest) =>
    okA (mk x.width (xrm x.width m) (.avx (avxReg x.width r))) rest
  else none

/-- A VEX instruction `op reg, r/m` whose r/m operand is an xmm register or memory at any width (`vpmovzx*`,
`vpmovsx*`, `vpbroadcast*`; VEX.vvvv unused), if `ok`. -/
def vexX (x : Vex) (ok : Bool) (mk : (w : AvxWidth) → AvxDst w → AvxRegOrMem .W128 → AvxOperation w)
    (p : Prefixes) (bs : List Nat) : Out :=
  if ok && x.v == 0 then (modrm p bs).bind fun (r, m, rest) =>
    okA (mk x.width (.avx (avxReg x.width r)) (xrm .W128 m)) rest
  else none

/-- A VEX shift `op reg, vvvv, xmm/m128` by the low quadword of its last operand, if `ok`. -/
def vexShiftX (x : Vex) (ok : Bool)
    (mk : (w : AvxWidth) → AvxDst w → AvxRegOrMem w → AvxShiftCount → AvxOperation w) (p : Prefixes)
    (bs : List Nat) : Out :=
  if ok then (modrm p bs).bind fun (r, m, rest) =>
    okA (mk x.width (.avx (avxReg x.width r)) (.avx (avxReg x.width x.v)) (.regOrMem (xrm .W128 m))) rest
  else none

/-- The VEX shifts by an immediate of the groups `VEX.66.0F 71`, `72`, `73`: the register field picks the
shift, VEX.vvvv is the destination and the r/m operand (a register) the source. -/
def vexShiftGroup (x : Vex) (p : Prefixes) (n : Width) (bs : List Nat) : Out :=
  (modrm p bs).bind fun (k, m, rest) =>
  match m with
  | .mem _ => none
  | .reg s => (imm8 rest).bind fun (i, rest) =>
    let w := x.width
    let d : AvxDst w := .avx (avxReg w x.v)
    let src : AvxRegOrMem w := .avx (avxReg w s)
    match k % 8, n with
    | 2, n => okA (.vpsrl n d src (.imm8 i)) rest
    | 4, .W16 => okA (.vpsra .W16 d src (.imm8 i)) rest
    | 4, .W32 => okA (.vpsra .W32 d src (.imm8 i)) rest
    | 6, n => okA (.vpsll n d src (.imm8 i)) rest
    | 3, .W64 => okA (.vpsrldq d src i) rest
    | 7, .W64 => okA (.vpslldq d src i) rest
    | _, _ => none

/-- `vpextr*` (VEX.128, VEX.vvvv unused): lane `i` of `n` bits of the register field's xmm register to a
32-bit register (64 bits for `q`) or to memory. -/
def vexPextr (x : Vex) (p : Prefixes) (n : Width) (bs : List Nat) : Out :=
  if x.l || x.v != 0 then none else
  (modrm p bs).bind fun (r, m, rest) => (imm8 rest).bind fun (i, rest) =>
    let s := avxReg .W128 r
    match m, n with
    | .reg g, .W64 => okA (.vpextr .W64 (.reg (reg p .W64 g)) s i) rest
    | .reg g, n => okA (.vpextr n (w' := .W32) (.reg (reg p .W32 g)) s i) rest
    | .mem a, n => okA (.vpextr n (w' := n) (.mem a) s i) rest

/-- `vpinsr*` (VEX.128): the register field's xmm register is VEX.vvvv's with lane `i` of `n` bits from a
32-bit register (64 bits for `q`) or from memory. -/
def vexPinsr (x : Vex) (p : Prefixes) (n : Width) (bs : List Nat) : Out :=
  if x.l then none else
  (modrm p bs).bind fun (r, m, rest) => (imm8 rest).bind fun (i, rest) =>
    let d := avxReg .W128 r
    let a := avxReg .W128 x.v
    match m, n with
    | .reg g, .W64 => okA (.vpinsr .W64 d a (.reg (reg p .W64 g)) i) rest
    | .reg g, n => okA (.vpinsr n (w' := .W32) d a (.reg (reg p .W32 g)) i) rest
    | .mem a', n => okA (.vpinsr n (w' := n) d a (.mem a') i) rest

/-- **The AVX and AVX2 rows of VEX** (Graken): the integer operations, the moves, AES, PCLMULQDQ and GFNI,
and AVX2's permutes, broadcasts, blends and variable shifts. VEX.W is checked where the SDM gives it (`W0`,
`W1`) and ignored where it says `WIG`; VEX.L where an instruction has one width. -/
def vexAvx (x : Vex) (p : Prefixes) (op : Nat) (bs : List Nat) : Out :=
  let w0 := !p.w
  let l0 := !x.l
  match x.map, x.pp, op with
  -- VEX.0F 10/11  vmovups load/store        VEX.0F 28/29  vmovaps load/store        VEX.0F C6 ib  vshufps
  | 1, 0, 0x10 => vex2 x true (fun _ => .vmovups) p bs
  | 1, 0, 0x11 => vexStore x true (fun _ => .vmovups) p bs
  | 1, 0, 0x28 => vex2 x true (fun _ => .vmovaps) p bs
  | 1, 0, 0x29 => vexStore x true (fun _ => .vmovaps) p bs
  | 1, 0, 0xC6 => vex3i x true (fun _ => .vshufps) p bs
  -- VEX.128.0F 77  vzeroupper
  | 1, 0, 0x77 => if l0 && x.v == 0 then okA (w := .W128) .vzeroupper bs else none
  -- VEX.66.0F 60..6D  vpunpckl, vpackss, vpcmpgt, vpackus, vpunpckh
  | 1, 1, 0x60 => vex3 x true (fun _ => .vpunpckl .W8) p bs
  | 1, 1, 0x61 => vex3 x true (fun _ => .vpunpckl .W16) p bs
  | 1, 1, 0x62 => vex3 x true (fun _ => .vpunpckl .W32) p bs
  | 1, 1, 0x63 => vex3 x true (fun _ => .vpackss .W16) p bs
  | 1, 1, 0x64 => vex3 x true (fun _ => .vpcmpgt .W8) p bs
  | 1, 1, 0x65 => vex3 x true (fun _ => .vpcmpgt .W16) p bs
  | 1, 1, 0x66 => vex3 x true (fun _ => .vpcmpgt .W32) p bs
  | 1, 1, 0x67 => vex3 x true (fun _ => .vpackus .W16) p bs
  | 1, 1, 0x68 => vex3 x true (fun _ => .vpunpckh .W8) p bs
  | 1, 1, 0x69 => vex3 x true (fun _ => .vpunpckh .W16) p bs
  | 1, 1, 0x6A => vex3 x true (fun _ => .vpunpckh .W32) p bs
  | 1, 1, 0x6B => vex3 x true (fun _ => .vpackss .W32) p bs
  | 1, 1, 0x6C => vex3 x true (fun _ => .vpunpckl .W64) p bs
  | 1, 1, 0x6D => vex3 x true (fun _ => .vpunpckh .W64) p bs
  -- VEX.128.66.0F.W0 6E  vmovd xmm, r/m32        VEX.128.66.0F.W1 6E  vmovq xmm, r/m64
  | 1, 1, 0x6E => if l0 && x.v == 0 then (modrm p bs).bind fun (r, m, rest) =>
      let d := avxReg .W128 r
      if p.w then okA (.vmovIn .W64 d (rmAt p .W64 m)) rest else okA (.vmovIn .W32 d (rmAt p .W32 m)) rest
    else none
  -- VEX.66.0F 6F/7F  vmovdqa load/store        VEX.F3.0F 6F/7F  vmovdqu load/store
  | 1, 1, 0x6F => vex2 x true (fun _ => .vmovdqa) p bs
  | 1, 2, 0x6F => vex2 x true (fun _ => .vmovdqu) p bs
  | 1, 1, 0x7F => vexStore x true (fun _ => .vmovdqa) p bs
  | 1, 2, 0x7F => vexStore x true (fun _ => .vmovdqu) p bs
  -- VEX.66.0F 70 ib  vpshufd        VEX.F3.0F 70 ib  vpshufhw        VEX.F2.0F 70 ib  vpshuflw
  | 1, 1, 0x70 => vex2i x true (fun _ => .vpshufd) p bs
  | 1, 2, 0x70 => vex2i x true (fun _ => .vpshufhw) p bs
  | 1, 3, 0x70 => vex2i x true (fun _ => .vpshuflw) p bs
  -- VEX.66.0F 71/72/73 /n ib  the shifts by an immediate (VEX.vvvv the destination)
  | 1, 1, 0x71 => vexShiftGroup x p .W16 bs
  | 1, 1, 0x72 => vexShiftGroup x p .W32 bs
  | 1, 1, 0x73 => vexShiftGroup x p .W64 bs
  -- VEX.66.0F 74..76  vpcmpeqb, w, d
  | 1, 1, 0x74 => vex3 x true (fun _ => .vpcmpeq .W8) p bs
  | 1, 1, 0x75 => vex3 x true (fun _ => .vpcmpeq .W16) p bs
  | 1, 1, 0x76 => vex3 x true (fun _ => .vpcmpeq .W32) p bs
  -- VEX.128.66.0F.W0 7E  vmovd r/m32, xmm (W1: vmovq r/m64)        VEX.128.F3.0F 7E  vmovq xmm, xmm/m64
  | 1, 1, 0x7E => if l0 && x.v == 0 then (modrm p bs).bind fun (r, m, rest) =>
      let s := avxReg .W128 r
      if p.w then okA (.vmovOut .W64 (rmAt p .W64 m) s) rest else okA (.vmovOut .W32 (rmAt p .W32 m) s) rest
    else none
  | 1, 2, 0x7E => if l0 && x.v == 0 then (modrm p bs).bind fun (r, m, rest) =>
      match m with
      | .reg q => okA (.vmovq (avxReg .W128 r) (avxReg .W128 q)) rest
      | .mem a => okA (.vmovIn .W64 (avxReg .W128 r) (.mem a)) rest
    else none
  -- VEX.128.66.0F.W0 C4 ib  vpinsrw xmm, xmm, r32/m16        VEX.128.66.0F.W0 C5 ib  vpextrw r32, xmm
  | 1, 1, 0xC4 => if w0 then vexPinsr x p .W16 bs else none
  | 1, 1, 0xC5 => if w0 && l0 && x.v == 0 then (modrm p bs).bind fun (r, m, rest) => (imm8 rest).bind fun (i, rest) =>
      match m with
      | .reg s => okA (.vpextr .W16 (w' := .W32) (.reg (reg p .W32 r)) (avxReg .W128 s) i) rest
      | .mem _ => none
    else none
  -- VEX.66.0F D1..D3  vpsrlw, d, q by xmm/m128        D4  vpaddq        D5  vpmullw
  | 1, 1, 0xD1 => vexShiftX x true (fun _ => .vpsrl .W16) p bs
  | 1, 1, 0xD2 => vexShiftX x true (fun _ => .vpsrl .W32) p bs
  | 1, 1, 0xD3 => vexShiftX x true (fun _ => .vpsrl .W64) p bs
  | 1, 1, 0xD4 => vex3 x true (fun _ => .vpadd .W64) p bs
  | 1, 1, 0xD5 => vex3 x true (fun _ => .vpmull .W16) p bs
  -- VEX.128.66.0F D6  vmovq xmm/m64, xmm
  | 1, 1, 0xD6 => if l0 && x.v == 0 then (modrm p bs).bind fun (r, m, rest) =>
      match m with
      | .reg q => okA (.vmovq (avxReg .W128 q) (avxReg .W128 r)) rest
      | .mem a => okA (.vmovOut .W64 (.mem a) (avxReg .W128 r)) rest
    else none
  -- VEX.66.0F DA  vpminub        DB  vpand        DE  vpmaxub        DF  vpandn
  | 1, 1, 0xDA => vex3 x true (fun _ => .vpminu .W8) p bs
  | 1, 1, 0xDB => vex3 x true (fun _ => .vpand) p bs
  | 1, 1, 0xDE => vex3 x true (fun _ => .vpmaxu .W8) p bs
  | 1, 1, 0xDF => vex3 x true (fun _ => .vpandn) p bs
  -- VEX.66.0F E1, E2  vpsraw, vpsrad by xmm/m128        E5  vpmulhw        EA  vpminsw        EB  vpor
  -- EE  vpmaxsw        EF  vpxor
  | 1, 1, 0xE1 => vexShiftX x true (fun _ => .vpsra .W16) p bs
  | 1, 1, 0xE2 => vexShiftX x true (fun _ => .vpsra .W32) p bs
  | 1, 1, 0xE5 => vex3 x true (fun _ => .vpmulhw) p bs
  | 1, 1, 0xEA => vex3 x true (fun _ => .vpmins .W16) p bs
  | 1, 1, 0xEB => vex3 x true (fun _ => .vpor) p bs
  | 1, 1, 0xEE => vex3 x true (fun _ => .vpmaxs .W16) p bs
  | 1, 1, 0xEF => vex3 x true (fun _ => .vpxor) p bs
  -- VEX.66.0F F1..F3  vpsllw, d, q by xmm/m128        F4  vpmuludq        F8..FB  vpsub        FC..FE  vpadd
  | 1, 1, 0xF1 => vexShiftX x true (fun _ => .vpsll .W16) p bs
  | 1, 1, 0xF2 => vexShiftX x true (fun _ => .vpsll .W32) p bs
  | 1, 1, 0xF3 => vexShiftX x true (fun _ => .vpsll .W64) p bs
  | 1, 1, 0xF4 => vex3 x true (fun _ => .vpmuludq) p bs
  | 1, 1, 0xF8 => vex3 x true (fun _ => .vpsub .W8) p bs
  | 1, 1, 0xF9 => vex3 x true (fun _ => .vpsub .W16) p bs
  | 1, 1, 0xFA => vex3 x true (fun _ => .vpsub .W32) p bs
  | 1, 1, 0xFB => vex3 x true (fun _ => .vpsub .W64) p bs
  | 1, 1, 0xFC => vex3 x true (fun _ => .vpadd .W8) p bs
  | 1, 1, 0xFD => vex3 x true (fun _ => .vpadd .W16) p bs
  | 1, 1, 0xFE => vex3 x true (fun _ => .vpadd .W32) p bs
  -- VEX.66.0F38 00  vpshufb        17  vptest        20..25  vpmovsx        30..35  vpmovzx
  | 2, 1, 0x00 => vex3 x true (fun _ => .vpshufb) p bs
  | 2, 1, 0x17 => vex2 x true (fun _ a b => .vptest a b) p bs
  | 2, 1, 0x20 => vexX x true (fun _ => .vpmovsx .W8 .W16) p bs
  | 2, 1, 0x21 => vexX x true (fun _ => .vpmovsx .W8 .W32) p bs
  | 2, 1, 0x22 => vexX x true (fun _ => .vpmovsx .W8 .W64) p bs
  | 2, 1, 0x23 => vexX x true (fun _ => .vpmovsx .W16 .W32) p bs
  | 2, 1, 0x24 => vexX x true (fun _ => .vpmovsx .W16 .W64) p bs
  | 2, 1, 0x25 => vexX x true (fun _ => .vpmovsx .W32 .W64) p bs
  | 2, 1, 0x30 => vexX x true (fun _ => .vpmovzx .W8 .W16) p bs
  | 2, 1, 0x31 => vexX x true (fun _ => .vpmovzx .W8 .W32) p bs
  | 2, 1, 0x32 => vexX x true (fun _ => .vpmovzx .W8 .W64) p bs
  | 2, 1, 0x33 => vexX x true (fun _ => .vpmovzx .W16 .W32) p bs
  | 2, 1, 0x34 => vexX x true (fun _ => .vpmovzx .W16 .W64) p bs
  | 2, 1, 0x35 => vexX x true (fun _ => .vpmovzx .W32 .W64) p bs
  -- VEX.66.0F38 29  vpcmpeqq        2B  vpackusdw        VEX.256.66.0F38.W0 36  vpermd        37  vpcmpgtq
  | 2, 1, 0x29 => vex3 x true (fun _ => .vpcmpeq .W64) p bs
  | 2, 1, 0x2B => vex3 x true (fun _ => .vpackus .W32) p bs
  | 2, 1, 0x36 => vex3 x (x.l && w0) (fun _ => .vperm .W32) p bs
  | 2, 1, 0x37 => vex3 x true (fun _ => .vpcmpgt .W64) p bs
  -- VEX.66.0F38 38..3F  vpminsb, vpminsd, vpminuw, vpminud, vpmaxsb, vpmaxsd, vpmaxuw, vpmaxud        40  vpmulld
  | 2, 1, 0x38 => vex3 x true (fun _ => .vpmins .W8) p bs
  | 2, 1, 0x39 => vex3 x true (fun _ => .vpmins .W32) p bs
  | 2, 1, 0x3A => vex3 x true (fun _ => .vpminu .W16) p bs
  | 2, 1, 0x3B => vex3 x true (fun _ => .vpminu .W32) p bs
  | 2, 1, 0x3C => vex3 x true (fun _ => .vpmaxs .W8) p bs
  | 2, 1, 0x3D => vex3 x true (fun _ => .vpmaxs .W32) p bs
  | 2, 1, 0x3E => vex3 x true (fun _ => .vpmaxu .W16) p bs
  | 2, 1, 0x3F => vex3 x true (fun _ => .vpmaxu .W32) p bs
  | 2, 1, 0x40 => vex3 x true (fun _ => .vpmull .W32) p bs
  -- VEX.66.0F38 45  vpsrlvd (W0), vpsrlvq (W1)        46  vpsravd (W0)        47  vpsllvd (W0), vpsllvq (W1)
  | 2, 1, 0x45 => vex3 x true (fun _ => .vpsrlv (if p.w then .W64 else .W32)) p bs
  | 2, 1, 0x46 => vex3 x w0 (fun _ => .vpsrav .W32) p bs
  | 2, 1, 0x47 => vex3 x true (fun _ => .vpsllv (if p.w then .W64 else .W32)) p bs
  -- VEX.66.0F38.W0 58, 59, 78, 79  vpbroadcastd, q, b, w
  | 2, 1, 0x58 => vexX x w0 (fun _ => .vpbroadcast .W32) p bs
  | 2, 1, 0x59 => vexX x w0 (fun _ => .vpbroadcast .W64) p bs
  | 2, 1, 0x78 => vexX x w0 (fun _ => .vpbroadcast .W8) p bs
  | 2, 1, 0x79 => vexX x w0 (fun _ => .vpbroadcast .W16) p bs
  -- VEX.66.0F38.W0 CF  vgf2p8mulb
  | 2, 1, 0xCF => vex3 x w0 (fun _ => .vgf2p8mulb) p bs
  -- VEX.128.66.0F38 DB  vaesimc        VEX.66.0F38 DC..DF  vaesenc, vaesenclast, vaesdec, vaesdeclast
  | 2, 1, 0xDB => vex2 x l0 (fun _ => .vaesimc) p bs
  | 2, 1, 0xDC => vex3 x true (fun _ => .vaesenc) p bs
  | 2, 1, 0xDD => vex3 x true (fun _ => .vaesenclast) p bs
  | 2, 1, 0xDE => vex3 x true (fun _ => .vaesdec) p bs
  | 2, 1, 0xDF => vex3 x true (fun _ => .vaesdeclast) p bs
  -- VEX.256.66.0F3A.W1 00 ib  vpermq        VEX.66.0F3A.W0 02 ib  vpblendd
  | 3, 1, 0x00 => vex2i x (x.l && p.w) (fun _ => .vpermq) p bs
  | 3, 1, 0x02 => vex3i x w0 (fun _ => .vpblendd) p bs
  -- VEX.66.0F3A 0E ib  vpblendw        0F ib  vpalignr
  | 3, 1, 0x0E => vex3i x true (fun _ => .vpblendw) p bs
  | 3, 1, 0x0F => vex3i x true (fun _ => .vpalignr) p bs
  -- VEX.128.66.0F3A.W0 14, 15  vpextrb, vpextrw        16  vpextrd (W0), vpextrq (W1)
  | 3, 1, 0x14 => if w0 then vexPextr x p .W8 bs else none
  | 3, 1, 0x15 => if w0 then vexPextr x p .W16 bs else none
  | 3, 1, 0x16 => vexPextr x p (if p.w then .W64 else .W32) bs
  -- VEX.128.66.0F3A.W0 20  vpinsrb        22  vpinsrd (W0), vpinsrq (W1)
  | 3, 1, 0x20 => if w0 then vexPinsr x p .W8 bs else none
  | 3, 1, 0x22 => vexPinsr x p (if p.w then .W64 else .W32) bs
  -- VEX.256.66.0F3A.W0 38 ib  vinserti128 ymm, ymm, xmm/m128        39 ib  vextracti128 xmm/m128, ymm
  | 3, 1, 0x38 => if x.l && w0 then (modrm p bs).bind fun (r, m, rest) => (imm8 rest).bind fun (i, rest) =>
      okA (.vinserti128 (.avx (avxReg .W256 r)) (.avx (avxReg .W256 x.v)) (xrm .W128 m) i) rest
    else none
  | 3, 1, 0x39 => if x.l && w0 && x.v == 0 then (modrm p bs).bind fun (r, m, rest) => (imm8 rest).bind fun (i, rest) =>
      okA (w := .W256) (.vextracti128 (xrm .W128 m) (avxReg .W256 r) i) rest
    else none
  -- VEX.66.0F3A 44 ib  vpclmulqdq        VEX.256.66.0F3A.W0 46 ib  vperm2i128
  | 3, 1, 0x44 => vex3i x true (fun _ => .vpclmulqdq) p bs
  | 3, 1, 0x46 => if x.l && w0 then (modrm p bs).bind fun (r, m, rest) => (imm8 rest).bind fun (i, rest) =>
      okA (w := .W256) (.vperm2i128 (.avx (avxReg .W256 r)) (.avx (avxReg .W256 x.v)) (xrm .W256 m) i) rest
    else none
  -- VEX.66.0F3A.W0 4C /is4  vpblendvb: the mask register in bits 7..4 of the last byte
  | 3, 1, 0x4C => if w0 then (modrm p bs).bind fun (r, m, rest) =>
      match rest with
      | b :: rest =>
        let w := x.width
        okA (.vpblendvb (.avx (avxReg w r)) (.avx (avxReg w x.v)) (xrm w m) (avxReg w (b / 16 % 16))) rest
      | [] => none
    else none
  -- VEX.66.0F3A.W1 CE ib  vgf2p8affineqb        CF ib  vgf2p8affineinvqb
  | 3, 1, 0xCE => vex3i x p.w (fun _ => .vgf2p8affineqb) p bs
  | 3, 1, 0xCF => vex3i x p.w (fun _ => .vgf2p8affineinvqb) p bs
  -- VEX.128.66.0F3A DF ib  vaeskeygenassist
  | 3, 1, 0xDF => vex2i x l0 (fun _ => .vaeskeygenassist) p bs
  | _, _, _ => none

/-- The rows of VEX (Graken). -/
def vexRow (x : Vex) (p : Prefixes) (op : Nat) (bs : List Nat) : Out :=
  vexBmi x p op bs <|> vexAvx x p op bs

/-- A VEX prefix (`C5` and one byte, or `C4` and two bytes) and the instruction after it (Graken). The register
fields R, X, B (stored inverted) and W go into a `Prefixes` value (as REX would), with `rex` set. -/
def vex (c : Nat) (bs : List Nat) : Out :=
  let mk (r x b w : Bool) (map : Nat) (v : Nat) : Vex × Prefixes :=
    ({ map, pp := v % 4, l := v / 4 % 2 = 1, v := 15 - v / 8 % 16 },
     ⟨false, 0, true, w, if r then 0 else 8, if x then 0 else 8, if b then 0 else 8⟩)
  if c = 0xC5 then
    match bs with
    | b1 :: op :: rest =>
      let (x, p) := mk (b1 / 128 = 1) true true false 1 b1
      vexRow x p op rest
    | _ => none
  else
    match bs with
    | b1 :: b2 :: op :: rest =>
      let (x, p) := mk (b1 / 128 = 1) (b1 / 64 % 2 = 1) (b1 / 32 % 2 = 1) (b2 / 128 = 1) (b1 % 32) b2
      vexRow x p op rest
    | _ => none

/-- The operation is 16 bits wide. -/
def Decoded.wide16 : Decoded → Bool
  | .instr (.regular _ .W16 _) => true
  | _ => false

/-- (Graken) The prefixes `66`, `F2` and `F3` at the front of `bs`, in any order, `66` at most once and one of
`F2`, `F3` at most once (`n` bytes at most): whether `66` is there, which of `F2` and `F3` is (`0` for
neither), and the bytes after them. A second `66`, or `F2` after `F3`, is left in front of the opcode, which no
row reads. -/
def legacyPrefixes : Nat → Bool → Nat → List Nat → Bool × Nat × List Nat
  | n + 1, o, r, b :: bs =>
    if b = 0x66 ∧ o = false then legacyPrefixes n true r bs
    else if (b = 0xF2 ∨ b = 0xF3) ∧ r = 0 then legacyPrefixes n o b bs
    else (o, r, b :: bs)
  | _, o, r, bs => (o, r, bs)

/-- The prefixes at the front of `bs`, in the order `66`, `F2` or `F3` (in either order, Graken), REX, and the
bytes after them. -/
def prefixes (bs : List Nat) : Prefixes × List Nat :=
  let (opsize, rep, bs) := legacyPrefixes 2 false 0 bs
  match bs with
  | b :: rest =>
    if 0x40 ≤ b ∧ b < 0x50 then
      (⟨opsize, rep, true, b / 8 % 2 = 1, b / 4 % 2 * 8, b / 2 % 2 * 8, b % 2 * 8⟩, rest)
    else (⟨opsize, rep, false, false, 0, 0, 0⟩, bs)
  | [] => (⟨opsize, rep, false, false, 0, 0, 0⟩, bs)

/-- **The instruction at the front of the bytes `bs` and its length in bytes**, or `none` when the bytes do not
start with an instruction of the table. The prefix `66` is read only before an operation that it makes 16 bits wide
(before any other it is refused: no row of the table gives it a meaning there). The length is the number of bytes
the rows have taken; the last test says that it is at least one. No row fails it (each takes its opcode byte); it is
written out so that the length is positive by the definition alone (`decode_pos`). -/
def decode (bs : List Nat) : Option (Decoded × Nat) :=
  let (p, body) := prefixes bs
  -- (Graken) each answer says whether its row read the prefixes itself (`true`: Graken's rows, which take
  -- `66`, `F2` or `F3` as a mandatory prefix or `F3` as `rep`), or not (`false`: Doppio's rows, under Doppio's test
  -- of `66`)
  let out : Option ((Decoded × List Nat) × Bool) := match body with
    | [] => none
    | op :: rest =>
      if op = 0xC4 ∨ op = 0xC5 then
        if p.opsize ∨ p.rep ≠ 0 ∨ p.rex then none else (vex op rest).map (·, true)
      else if op = 0x0F then
        match rest with
        | [] => none
        | 0x38 :: op :: rest => (row0F38 p op rest).map (·, true)
        | 0x3A :: op :: rest => (row0F3A p op rest).map (·, true)
        | op :: rest =>
          match sse0F p op rest with
          | some d => some (d, true)
          | none => (row0F p op rest).map (·, false)
      else
        match rowString p op rest with
        | some d => some (d, true)
        | none => (row p op rest).map (·, false)
  out.bind fun ((d, rest), own) =>
    if ¬ own ∧ (p.opsize ∧ ¬ d.wide16 ∨ p.rep ≠ 0) then none
    else if rest.length < bs.length then some (d, bs.length - rest.length) else none

/-- An instruction that `decode` reads takes at least one byte and no more than the bytes given. -/
theorem decode_pos {bs : List Nat} {d : Decoded} {n : Nat} (h : decode bs = some (d, n)) : 0 < n ∧ n ≤ bs.length := by
  unfold decode at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨⟨d', rest⟩, own⟩, -, h⟩ := h
  dsimp only at h
  split at h
  · exact nomatch h
  · split at h
    · rename_i hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      omega
    · exact nomatch h

end Doppio.Bytes
