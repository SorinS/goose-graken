module

import GrakenTests.Nasm.Support
meta import GrakenTests.Nasm.Support
import Doppio.Bytes.Decode
meta import Doppio.Bytes.Decode

/-!
# The NASM reader against nasm's bytes

For each file `tests/nasm/bytes/<name>.asm`, `tools/nasm/fixtures.py` recorded in `<name>.tsv` the bytes
`nasm -f bin` writes for each line (at `-O0`, unless the file asks for other flags). Here every line the
reader reads as an instruction is decoded from its bytes by Doppio's decoder (`Doppio.Bytes.decode`), and
the decoder's instruction must be the reader's, with

* the labels at their addresses (nasm's flat binary starts at 0) and `after_current_instruction` at the
  end of the instruction, so that a branch, a call or a RIP-relative operand is a distance, as the
  decoder gives it; a conditional jump is the decoder's `Decoded.jcc` with that distance;
* the immediates of an operation narrower than 64 bits taken modulo `2 ^ width` (the decoder gives
  `0..2^width-1`, Kraken's parser and the reader the number as written; Kraken reads the low bits only).

Data words are compared with their bytes. A line the decoder has no row for is counted, by mnemonic: the
decoder reads only the opcode rows of Doppio's own program (no SSE, VEX or EVEX, no rotates, `bt`, string
instructions, ...). The lines marked `divergent:` in a fixture are those whose instruction nasm writes
otherwise than the text says; each must differ from the decoder's reading, and all others must not.
-/

open Lean Meta Kraken.X64 Graken.Nasm GrakenTests.Nasm Doppio.Bytes

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

partial def hexBytes (cs : List Char) : List Nat :=
  match cs with
  | a :: b :: rest => (16 * hexVal a + hexVal b) :: hexBytes rest
  | _ => []

/-- A fixture's listing: each line's offset and bytes. -/
def readTsv (text : String) : Array (Nat × Nat × List Nat) :=
  ((text.splitOn "\n").drop 1).toArray.filterMap fun l =>
    match l.splitOn "\t" with
    | [n, o, h] => match n.toNat?, o.toNat? with
      | some n, some o => some (n, o, hexBytes h.toList)
      | _, _ => none
    | _ => none

def evalC (addr : Std.HashMap String Int) (next : Int) : ConstExpr → Option Int
  | .label l => addr[l]?
  | .int64 i => some i.toInt
  | .after_current_instruction => some next
  | .add a b => do return (← evalC addr next a) + (← evalC addr next b)
  | .sub a b => do return (← evalC addr next a) - (← evalC addr next b)

/-- Every constant a number: the labels at their addresses, `after_current_instruction` at `next`. -/
def resolve (addr : Std.HashMap String Int) (next : Int) (i : Instr) : Instr :=
  mapInstr ⟨fun e => match evalC addr next e with | some v => .int64 (Int64.ofInt v) | none => e, id⟩ i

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

def showI (i : Instr) : String := toString (Kraken.Directive.instr i : Directive)

/-- The little-endian bytes of `v` modulo `2 ^ (8 * k)`. -/
def leBytes (k : Nat) (v : Int) : List Nat :=
  let u := (v % (2 ^ (8 * k) : Int)).toNat
  (List.range k).map fun j => u / 256 ^ j % 256

/-- Check one fixture; its summary. -/
def checkFixture (name : String) : MetaM String := do
  let asm ← IO.FS.readFile s!"tests/nasm/bytes/{name}.asm"
  let src := (asm.splitOn "\n").toArray
  let rows := readTsv (← IO.FS.readFile s!"tests/nasm/bytes/{name}.tsv")
  let items ← match readText asm with
    | .ok x => pure x
    | .error e => throwError "{name}.asm: {e}"
  let total := rows.foldl (fun acc (_, o, bs) => max acc (o + bs.length)) 0
  -- a label is at the first byte of the lines from its own on
  let addrOf (n : Nat) : Nat := (rows.find? (·.1 ≥ n)).map (·.2.1) |>.getD total
  let mut addr : Std.HashMap String Int := {}
  for (n, it) in items do
    if let .label l := it then addr := addr.insert l (addrOf n)
  let bytesAt (n : Nat) : Option (Nat × List Nat) := (rows.find? (·.1 == n)).map (·.2)
  let isDivergent (n : Nat) : Bool := ((src[n - 1]?.getD "").splitOn "; divergent:").length > 1
  let mut same := 0
  let mut divergent : Array String := #[]
  let mut undecodable : Std.HashMap String Nat := {}
  let mut wrong : Array String := #[]
  let mut words : Std.HashMap Nat (List Nat) := {}
  for (n, it) in items do
    let text := ((src[n - 1]?.getD "").splitOn ";").head!.trimAscii.toString
    match it with
    | .instr i =>
      let some (off, bs) := bytesAt n | wrong := wrong.push s!"line {n}: no bytes"; continue
      match decode bs with
      | none =>
        let mn := (text.splitOn " ").head!
        undecodable := undecodable.insert mn (undecodable.getD mn 0 + 1)
      | some (d, len) =>
        let next : Int := off + len
        let ok : Bool := len == bs.length && match d, i with
          | .instr j, i => norm j == norm (resolve addr next i)
          | .jcc cc rel, .regular _ _ (.jcc cc' l) => cc == cc' && addr[l]?.map (· - next) == some rel.toInt
          | _, _ => false
        let got := match d with
          | .instr j => showI j | .jcc cc rel => s!"j{cc} {rel.toInt} (distance)" | .syscall => "syscall"
        if ok && isDivergent n then wrong := wrong.push s!"line {n}: '{text}' is marked divergent but reads the same"
        else if ok then same := same + 1
        else if isDivergent n then divergent := divergent.push s!"  {text}  ->  {got}"
        else wrong := wrong.push s!"line {n}: '{text}': the reader gives {showI (resolve addr next i)}, the bytes {got}"
    | .word k c =>
      match evalC addr 0 c with
      | some v => words := words.insert n (words.getD n [] ++ leBytes k v)
      | none => wrong := wrong.push s!"line {n}: the data word has no value"
    | _ => pure ()
  let mut dataLines := 0
  for (n, bs) in words.toList do
    dataLines := dataLines + 1
    unless (bytesAt n).map (·.2) == some bs do wrong := wrong.push s!"line {n}: the data words are not nasm's bytes"
  let und := (undecodable.toList.toArray.qsort (·.1 < ·.1)).toList
  let undN := und.foldl (fun a (_, k) => a + k) 0
  return s!"{name}: {same} instructions read as the decoder reads nasm's bytes" ++
    (if dataLines > 0 then s!", {dataLines} lines of data words are nasm's bytes" else "") ++
    (if divergent.isEmpty then "" else s!"\n divergent, as marked ({divergent.size}):\n" ++ "\n".intercalate divergent.toList) ++
    (if undN == 0 then "" else s!"\n not in the decoder's table: {undN} lines: " ++
      ", ".intercalate (und.map fun (m, k) => if k == 1 then m else s!"{m} ×{k}")) ++
    (if wrong.isEmpty then "" else "\n WRONG:\n" ++ "\n".intercalate wrong.toList)

/--
info: programs: 141 instructions read as the decoder reads nasm's bytes, 5 lines of data words are nasm's bytes
 not in the decoder's table: 5 lines: call, jmp, pop, push ×2
-/
#guard_msgs in
run_meta do logInfo (← checkFixture "programs")
/--
info: divergent: 0 instructions read as the decoder reads nasm's bytes
 divergent, as marked (6):
  lea rax, [rbx*2]  ->  lea rax, [rbx+rbx*1+0]
  lea rax, [rbx*1]  ->  lea rax, [rbx+0]
  lea rax, [rbx*2+8]  ->  lea rax, [rbx+rbx*1+8]
  test rax, [rdi]  ->  test QWORD PTR [rdi+0], rax
  xchg rbx, rcx  ->  xchg rcx, rbx
  imul rax, 3  ->  imul rax, rax, 3
-/
#guard_msgs in
run_meta do logInfo (← checkFixture "divergent")
/--
info: divergent-ox: 6 instructions read as the decoder reads nasm's bytes
 divergent, as marked (3):
  mov rax, 1  ->  mov eax, 1
  mov rax, 0x80000000  ->  mov eax, 2147483648
  mov r9, 7  ->  mov r9d, 7
-/
#guard_msgs in
run_meta do logInfo (← checkFixture "divergent-ox")
/--
info: forms: 474 instructions read as the decoder reads nasm's bytes
 not in the decoder's table: 510 lines: adcx ×4, adox ×4, bsf ×6, bt ×12, btc ×12, btr ×12, bts ×12, cld, dec ×2, div, idiv ×7, imul ×8, inc ×2, jrcxz, mov, movaps ×3, movdqa ×3, movdqu ×3, movsb, movsd, movsq, movsw, movsx ×10, movups ×3, mul ×2, mulx ×4, neg ×2, nop, not ×2, paddb ×2, paddd ×2, paddq ×2, paddw ×2, pand ×2, pandn ×2, pop, popcnt ×6, por ×2, pshufd ×2, pslld ×3, psllq ×3, psllw ×3, psrld ×3, psrlq ×3, psrlw ×3, punpckhbw ×2, punpckhdq ×2, punpckhqdq ×2, punpckhwd ×2, punpcklbw ×2, punpckldq ×2, punpcklqdq ×2, punpcklwd ×2, push, pxor ×2, rcl ×24, rcr ×24, rep ×8, rol ×24, ror ×24, rorx ×4, sar ×6, sarx ×4, shl ×6, shld ×12, shlx ×4, shr ×6, shrd ×12, shrx ×4, std, stosb, stosd, stosq, stosw, tzcnt ×6, vmovaps ×6, vmovd ×4, vmovdqa ×6, vmovdqu ×6, vmovq ×5, vmovups ×6, vpaddb ×4, vpaddd ×4, vpaddq ×4, vpaddw ×4, vpand ×4, vpandn ×4, vperm2i128 ×2, vpermi2b ×4, vpermi2w ×4, vpor ×4, vprorq ×4, vpslld ×6, vpsllq ×6, vpsllw ×6, vpsrld ×8, vpsrlq ×6, vpsrlw ×6, vpunpckhbw ×4, vpunpckhdq ×4, vpunpckhqdq ×4, vpunpckhwd ×4, vpunpcklbw ×4, vpunpckldq ×4, vpunpcklqdq ×4, vpunpcklwd ×4, vpxor ×4, vzeroupper, xchg ×5
-/
#guard_msgs in
run_meta do logInfo (← checkFixture "forms")
