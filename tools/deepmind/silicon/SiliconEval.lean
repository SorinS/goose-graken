-- Graken's own file (Apache License 2.0; see NOTICE): the model's half of the Apple silicon check.
module

import Arm64.Trusted.ISA
import Arm64.Testing.Harness.Encode

/-!
# The Apple silicon check: DeepMind's model against the processor

`dm_silicon_eval RECORDS [SHOWN]` reads what `native` (`tools/deepmind/silicon/native.c`) wrote: for each
instruction of `forms.h`, the 32-bit word clang assembled and, for each case, the inputs it gave the
processor and the outputs it read back (v0–v7, x0–x7, NZCV, FPSR). For each form it decodes the word with
DeepMind's `Arm64.decode`, runs `Arm64.execInstPure` on a `CpuState Unit Unit` holding the inputs at
PC 0x10000, and requires the model to have run (status `.Running`, PC 0x10004) and to give the processor's
v0–v7, x0–x7, NZCV and FPSR. It prints every mismatch with its inputs (up to SHOWN per form, default all),
then one line per form and per family, and exits with 1 if anything differs or a word does not decode. It
also says whether DeepMind's untrusted encoder (`Arm64.encode`) gives the word back.
-/

open Arm64

/-- `n` bytes of `b` from `o`, little-endian. -/
def le (b : ByteArray) (o n : Nat) : Nat := Id.run do
  let mut acc := 0
  for k in [0:n] do
    acc := acc ||| ((b.get! (o + k)).toNat <<< (8 * k))
  return acc

/-- `v` in `digits` hexadecimal digits. -/
def hex (v digits : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 v)
  "".pushn '0' (digits - s.length) ++ s

/-- The registers the check sets and reads. -/
structure Regs where
  v : Array (BitVec 128)
  x : Array (BitVec 64)
  nzcv : BitVec 4
  fpsr : BitVec 32
  deriving BEq

/-- The 208 bytes of `b` from `o`, as `native` lays them out. -/
def Regs.parse (b : ByteArray) (o : Nat) : Regs :=
  { v := (Array.range 8).map fun k => BitVec.ofNat 128 (le b (o + 16 * k) 16)
    x := (Array.range 8).map fun k => BitVec.ofNat 64 (le b (o + 128 + 8 * k) 8)
    nzcv := BitVec.ofNat 4 (le b (o + 192) 8 >>> 28)
    fpsr := BitVec.ofNat 32 (le b (o + 200) 8) }

def Regs.dump (r : Regs) : String := Id.run do
  let mut s := ""
  for k in [0:8] do
    s := s ++ s!"    v{k} {hex r.v[k]!.toNat 32}\n"
  for k in [0:8] do
    s := s ++ s!"    x{k} {hex r.x[k]!.toNat 16}\n"
  return s ++ s!"    nzcv {hex r.nzcv.toNat 1}  fpsr {hex r.fpsr.toNat 8}\n"

def pc0 : BitVec 64 := 0x10000#64

/-- The model's state holding the inputs. -/
def load (r : Regs) : CpuState Unit Unit := Id.run do
  let mut s : CpuState Unit Unit := { os := (), pc := pc0, pstate := PState.ofBits4 r.nzcv, fpsr := r.fpsr }
  for k in [0:8] do
    s := s.writeVReg128 (BitVec.ofNat 5 k) r.v[k]!
    s := s.writeReg64 (.gpr (BitVec.ofNat 5 k)) r.x[k]!
  return s

/-- The registers of the model's state. -/
def store (s : CpuState Unit Unit) : Regs :=
  { v := (Array.range 8).map fun k => s.readVReg128 (BitVec.ofNat 5 k)
    x := (Array.range 8).map fun k => s.readReg64 (.gpr (BitVec.ofNat 5 k))
    nzcv := BitVec.ofBool s.pstate.n ++ BitVec.ofBool s.pstate.z ++ BitVec.ofBool s.pstate.c ++
      BitVec.ofBool s.pstate.v
    fpsr := s.fpsr }

/-- What differs between the processor's outputs and the model's, one line each. -/
def diffs (hw m : Regs) : List String := Id.run do
  let mut out := []
  for k in [0:8] do
    if hw.v[k]! != m.v[k]! then
      out := out ++ [s!"    v{k}: processor {hex hw.v[k]!.toNat 32}  model {hex m.v[k]!.toNat 32}"]
  for k in [0:8] do
    if hw.x[k]! != m.x[k]! then
      out := out ++ [s!"    x{k}: processor {hex hw.x[k]!.toNat 16}  model {hex m.x[k]!.toNat 16}"]
  if hw.nzcv != m.nzcv then
    out := out ++ [s!"    nzcv: processor {hex hw.nzcv.toNat 1}  model {hex m.nzcv.toNat 1}"]
  if hw.fpsr != m.fpsr then
    out := out ++ [s!"    fpsr: processor {hex hw.fpsr.toNat 8}  model {hex m.fpsr.toNat 8}"]
  return out

/-- Exactly `n` bytes from `h`. -/
def readExact (h : IO.FS.Handle) (n : Nat) : IO ByteArray := do
  let mut acc := ByteArray.empty
  while acc.size < n do
    let chunk ← h.read (n - acc.size).toUSize
    if chunk.isEmpty then
      throw <| IO.userError s!"the records end early ({acc.size} of {n} bytes)"
    acc := acc ++ chunk
  return acc

structure Tally where
  forms : Nat := 0
  cases : Nat := 0
  bad : Nat := 0
  formsBad : Nat := 0
  undecoded : Nat := 0

def Tally.add (t : Tally) (ncases bad : Nat) (decoded : Bool) : Tally :=
  if decoded then
    { t with forms := t.forms + 1, cases := t.cases + ncases, bad := t.bad + bad,
             formsBad := t.formsBad + (if bad == 0 then 0 else 1) }
  else
    { t with forms := t.forms + 1, undecoded := t.undecoded + 1 }

def Tally.line (t : Tally) : String :=
  s!"{t.forms} forms, {t.cases} cases, {t.bad} differ ({t.formsBad} forms)" ++
    (if t.undecoded == 0 then "" else s!", {t.undecoded} forms not decoded")

public def main (args : List String) : IO UInt32 := do
  let some (path, shown) := (match args with
      | [p] => some (p, 1000000000)
      | [p, n] => some (p, n.toNat!)
      | _ => none)
    | do IO.eprintln "usage: dm_silicon_eval RECORDS [SHOWN]"; return 2
  let h ← IO.FS.Handle.mk path .read
  let head ← readExact h 16
  if String.fromUTF8? (head.extract 0 8) != some "DMAPPLE1" then
    IO.eprintln s!"{path}: not native's records"
    return 2
  let nforms := le head 8 4
  let ncases := le head 12 4
  let mut families : Array (String × Tally) := #[]
  let mut total : Tally := {}
  let mut lines : Array String := #[]
  for _ in [0:nforms] do
    let fh ← readExact h 12
    let word := le fh 0 4
    let fam := String.fromUTF8! (← readExact h (le fh 4 4))
    let text := String.fromUTF8! (← readExact h (le fh 8 4))
    let w : BitVec 32 := BitVec.ofNat 32 word
    let label := s!"{text} ({hex word 8})"
    let (inst?, enc) := match decode w with
      | none => (none, "")
      | some i => (some i, if encode i == some w then "" else "  encode gives another word")
    let mut bad := 0
    for c in [0:ncases] do
      let rec_ ← readExact h 416
      match inst? with
      | none => pure ()
      | some inst =>
        let inp := Regs.parse rec_ 0
        let hw := Regs.parse rec_ 208
        let s := execInstPure inst (load inp)
        let ran := s.status == .Running && s.pc == pc0 + 4#64
        let m := store s
        if !ran || !(hw == m) then
          if bad < shown then
            IO.println s!"MISMATCH {label} case {c}"
            unless ran do
              IO.println s!"    the model did not run it: status {repr s.status}, pc {hex s.pc.toNat 16}"
            for d in diffs hw m do
              IO.println d
            IO.println s!"  inputs:\n{inp.dump}"
          bad := bad + 1
    let verdict := if inst?.isNone then "  NOT DECODED" else if bad == 0 then "" else s!"  {bad} differ"
    lines := lines.push s!"{fam}\t{label}\t{ncases} cases{verdict}{enc}"
    let same := fun (p : String × Tally) => p.1 == fam
    let prev : Tally := match families.find? same with
      | some p => p.2
      | none => {}
    let t := prev.add ncases bad inst?.isSome
    families := match families.findIdx? same with
      | some i => families.set! i (fam, t)
      | none => families.push (fam, t)
    total := total.add ncases bad inst?.isSome
  IO.println "\nForms:"
  for l in lines do
    IO.println s!"  {l}"
  IO.println "\nFamilies:"
  for (fam, t) in families do
    IO.println s!"  {fam}: {t.line}"
  IO.println s!"\nAll: {total.line}"
  return if total.bad == 0 && total.undecoded == 0 then 0 else 1
