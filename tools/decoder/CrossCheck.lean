module

import Kraken.X64.Parser
meta import Kraken.X64.Parser
import Kraken.X64.PrintIntel
meta import Kraken.X64.PrintIntel
import Doppio.Bytes.Decode
meta import Doppio.Bytes.Decode

/-!
Run by `tools/decoder/crosscheck.py` (`lake env lean tools/decoder/CrossCheck.lean`). For each line of the table
`CROSSCHECK_TSV` (a row of the decoder, the bytes of one instruction, llvm-mc's AT&T reading of them and GNU
objdump's, each `-` where the disassembler refuses the first byte and `len...: ...` where it reads an instruction of
another length), the bytes are decoded by `Doppio.Bytes.decode` and both readings are read by Kraken's AT&T parser.
Writes to `CROSSCHECK_OUT` one verdict per line: `agree` (the decoder's instruction is both disassemblers', as
Kraken's syntax, the immediates modulo their width, and takes all the bytes), `refused` (the decoder gives none),
`wrong` and the decoder's instruction (a disassembler refuses the bytes, reads another length or another
instruction), or `unread` and the decoder's instruction (no disagreement, but Kraken's parser cannot read a
disassembler's text, so it is not compared: to be checked by hand).
-/

open Lean Meta Kraken.X64 Doppio.Bytes

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

partial def hexBytes (cs : List Char) : List Nat :=
  match cs with
  | a :: b :: rest => (16 * hexVal a + hexVal b) :: hexBytes rest
  | _ => []

-- As GrakenTests/Nasm/Bytes.lean compares the reader's instruction with the decoder's.
def immMod (bits : Nat) : ConstExpr → ConstExpr
  | .int64 v => .int64 (Int64.ofNat (v.toInt % (2 ^ bits : Int)).toNat)
  | e => e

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

/-- An `xchg` of two registers in one order of its operands. Intel's tables list both orders for `86`, `87` and `90+r`,
llvm-mc and GNU objdump print them in opposite orders, and they are one instruction: Kraken's `xchg` of two registers
swaps them either way. (Here only: the byte test compares the reader's order with the decoder's.) -/
def xchgOrder {w : Width} : Operation w → Operation w
  | .xchg (.reg a) b => if reprStr b < reprStr a then .xchg (.reg b) a else .xchg (.reg a) b
  | op => op

def norm : Instr → Instr
  | .regular aw w op => .regular aw w (xchgOrder (normOp op))
  | i => i

/-- A disassembler's reading as one instruction of Kraken's syntax, if Kraken's parser reads it as one. -/
def readAtt (text : String) : MetaM (Option Instr) := do
  if text == "-" || text.startsWith "len" then return none
  try
    match ← Kraken.X64.Parser.Meta.parse text with
    | [Kraken.Directive.instr i] => return some i
    | _ => return none
  catch _ => return none

set_option maxHeartbeats 0 in
run_meta do
  let some tsv ← IO.getEnv "CROSSCHECK_TSV" | throwError "CROSSCHECK_TSV is not set"
  let some outPath ← IO.getEnv "CROSSCHECK_OUT" | throwError "CROSSCHECK_OUT is not set"
  let mut read : Std.HashMap String (Option Instr) := {}
  let mut out : Array String := #[]
  for l in ((← IO.FS.readFile tsv).splitOn "\n").drop 1 do
    let [_, hex, llvm, gnu] := l.splitOn "\t" | continue
    let bs := hexBytes hex.toList
    match decode bs with
    | none => out := out.push "refused"
    | some (d, n) =>
      let mine := match d with
        | .instr i => toString (Kraken.Directive.instr i : Directive)
        | .jcc cc rel => s!"j{cc} {rel.toInt}"
        | .jrcxz rel => s!"jrcxz {rel.toInt}"
        | .syscall => "syscall"
      let mut wrong := n != bs.length
      let mut unread := false
      for t in [llvm, gnu] do
        if t == "-" || t.startsWith "len" then
          wrong := true
          continue
        -- Kraken's syntax names the target of `jrcxz` by a label: the decoder's distance and the disassemblers' (as
        -- `crosscheck.py` writes GNU's) are compared as text
        if let .jrcxz _ := d then
          if t != mine then wrong := true
          continue
        let j ← match read[t]? with
          | some j => pure j
          | none => do
            let j ← readAtt t
            read := read.insert t j
            pure j
        match d, j with
        | .instr i, some j => if norm i != norm j then wrong := true
        | .instr _, none => unread := true
        | _, _ => wrong := true
      out := out.push (if wrong then s!"wrong\t{mine} ({n} bytes)"
        else if unread then s!"unread\t{mine} ({n} bytes)" else "agree")
  IO.FS.writeFile outPath ("\n".intercalate out.toList ++ "\n")
