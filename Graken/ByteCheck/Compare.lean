module

public import Graken.Nasm.Map
public import Doppio.Bytes.Decode
public import Kraken.X64.PrintIntel

/-!
# Bytes against text: one instruction

What it means for the bytes of one instruction, decoded by Doppio's decoder (`Doppio.Bytes.decode`), to be the
instruction Graken's NASM code reader gives for a line: the reader's instruction with its labels at their addresses is
the decoder's.

* Every constant of the reader's instruction becomes a number (`resolve`): each label its address, and
  `after_current_instruction` the address after the instruction, so that a branch, a call or a RIP-relative
  operand is a distance, as the decoder gives it. A label without an address stays a label, and then no decoded
  instruction is equal to it.
* A conditional jump is the decoder's `Decoded.jcc` and `jrcxz` its `Decoded.jrcxz` (Kraken's syntax names
  their targets by labels only), each with the distance to its label's address, modulo 2^64 as the processor
  adds it.
* The immediates of an operation narrower than 64 bits, and the 8-bit counts and immediates of the shifts and
  `rorx`, are compared modulo `2 ^ width` (`norm`): the decoder gives the number below `2 ^ width`, the reader
  the number as written (`-1`, say), and Kraken's semantics reads the low `width` bits only (`Operand.interp`).
  Nothing else is normalized.

The byte check (`Graken.ByteCheck.Check`) and the reader's test against nasm's bytes (`GrakenTests.Nasm.Bytes`)
both compare so. Trusted, as the check is.
-/

@[expose] public section

namespace Graken.ByteCheck

open Kraken.X64 Doppio.Bytes

/-- The value of a constant, with the labels at the addresses `addr` and `after_current_instruction` at
`next`, if every label it names has an address. -/
def evalC (addr : Std.HashMap String Int) (next : Int) : ConstExpr → Option Int
  | .label l => addr[l]?
  | .int64 i => some i.toInt
  | .after_current_instruction => some next
  | .add a b => do return (← evalC addr next a) + (← evalC addr next b)
  | .sub a b => do return (← evalC addr next a) - (← evalC addr next b)

/-- Every constant a number: the labels at their addresses, `after_current_instruction` at `next` (a constant
that names a label without an address is left as it is). -/
def resolve (addr : Std.HashMap String Int) (next : Int) (i : Instr) : Instr :=
  Graken.Nasm.mapInstr ⟨fun e => match evalC addr next e with | some v => .int64 (Int64.ofInt v) | none => e, id⟩ i

/-- A number modulo `2 ^ bits`. -/
def immMod (bits : Nat) : ConstExpr → ConstExpr
  | .int64 v => .int64 (Int64.ofNat (v.toInt % (2 ^ bits : Int)).toNat)
  | e => e

/-- The immediates of an operation narrower than 64 bits, and the 8-bit counts, modulo their width. -/
def normOp {w : Width} (op : Operation w) : Operation w :=
  let o (x : Operand w) : Operand w := match x with
    | .imm v => .imm (if w == .W64 then v else immMod w.bits v)
    | x => x
  let c (x : ShiftCountExpr) : ShiftCountExpr := match x with
    | .imm8 v => .imm8 (immMod 8 v)
    | x => x
  match op with
  | .mov d s => .mov d (o s) | .push s => .push (o s)
  | .add d s => .add d (o s) | .adc d s => .adc d (o s) | .sub d s => .sub d (o s) | .sbb d s => .sbb d (o s)
  | .and d s => .and d (o s) | .or d s => .or d (o s) | .xor d s => .xor d (o s)
  | .cmp a b => .cmp a (o b) | .test a b => .test a (o b) | .imul d a b => .imul d a (o b)
  | .bt a b => .bt a (o b) | .bts d s => .bts d (o s) | .btr d s => .btr d (o s) | .btc d s => .btc d (o s)
  | .shl d x => .shl d (c x) | .shr d x => .shr d (c x) | .sar d x => .sar d (c x)
  | .rol d x => .rol d (c x) | .ror d x => .ror d (c x) | .rcl d x => .rcl d (c x) | .rcr d x => .rcr d (c x)
  | .shld d s x => .shld d s (c x) | .shrd d s x => .shrd d s (c x)
  | .rorx d s i => .rorx d s (immMod 8 i)
  | op => op

def norm : Instr → Instr
  | .regular aw w op => .regular aw w (normOp op)
  | i => i

/-- **The decoded instruction `d`, which ends at `next`, is the reader's `i`** with its labels at `addr`. -/
def same (addr : Std.HashMap String Int) (next : Int) (d : Decoded) (i : Instr) : Bool :=
  match d, i with
  | .instr j, i => norm j == norm (resolve addr next i)
  | .jcc cc rel, .regular _ _ (.jcc cc' l) => cc == cc' && addr[l]?.map (fun a => Int64.ofInt (a - next)) == some rel
  | .jrcxz rel, .regular aw _ (.jrcxz l) => aw == .W64 && addr[l]?.map (fun a => Int64.ofInt (a - next)) == some rel
  | _, _ => false

/-- An instruction in Kraken's printing. -/
def showI (i : Instr) : String := toString (Kraken.Directive.instr i : Directive)

/-- What the decoder read, for messages. -/
def showD : Decoded → String
  | .instr j => showI j
  | .jcc cc rel => s!"j{cc} {rel.toInt} (a distance)"
  | .jrcxz rel => s!"jrcxz {rel.toInt} (a distance)"
  | .syscall => "syscall"

/-- The little-endian bytes of `v` modulo `2 ^ (8 * k)`. -/
def leBytes (k : Nat) (v : Int) : List Nat :=
  let u := (v % (2 ^ (8 * k) : Int)).toNat
  (List.range k).map fun j => u / 256 ^ j % 256

end Graken.ByteCheck
