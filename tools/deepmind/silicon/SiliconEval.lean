-- Graken's own file (Apache License 2.0; see NOTICE): the model's half of the silicon check.
module

import Arm64.Trusted.ISA
import Arm64.Testing.Harness.Encode

/-!
# The silicon check: DeepMind's model against a processor

`dm_silicon_eval RECORDS [SHOWN]` reads what `native` (`tools/deepmind/silicon/native.c`) wrote on an
AArch64 processor (an Apple M1, Graviton4): for each instruction of `forms.h` and `sve.h`, the 32-bit word
the C compiler's assembler made of it and, for each case, the inputs it gave the processor and the outputs it
read back: v0–v7, x0–x7, NZCV, FPSR, and p0–p7 and FFR (at a vector length of 128 bits v0–v7 are all of
z0–z7). For each form it decodes the word with DeepMind's `Arm64.decode`, runs `Arm64.execInstPure` on a
`CpuState Unit Unit` holding the inputs at PC 0x10000 (its SVE state at `vlLen = 0`, 128 bits, the model's
default), and requires the model to have run (status `.Running`, PC 0x10004) and to give the processor's
registers. It prints every mismatch with its inputs (up to SHOWN per form, default all), then one line per
form and per family, and exits with 1 if anything differs or a word of an `F` line does not decode.

A form of an `X` line is one the model is not expected to have: it passes when the model fails closed, by
not decoding the word or by `execInstPure` refusing it; if the model runs it, it is compared like the
others. A form the processor did not run (it lacks the feature, or refused the word with SIGILL) has no
cases; its line says what the model makes of the word. Each line also says whether DeepMind's untrusted
encoder (`Arm64.encode`) gives the word back.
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
  p : Array (BitVec 16)
  ffr : BitVec 16
  deriving BEq

/-- The size of a record: the registers as `native` lays them out. -/
def recordSize : Nat := 240

/-- The registers of the record of `b` at `o`. -/
def Regs.parse (b : ByteArray) (o : Nat) : Regs :=
  { v := (Array.range 8).map fun k => BitVec.ofNat 128 (le b (o + 16 * k) 16)
    x := (Array.range 8).map fun k => BitVec.ofNat 64 (le b (o + 128 + 8 * k) 8)
    nzcv := BitVec.ofNat 4 (le b (o + 192) 8 >>> 28)
    fpsr := BitVec.ofNat 32 (le b (o + 200) 8)
    p := (Array.range 8).map fun k => BitVec.ofNat 16 (le b (o + 208 + 2 * k) 2)
    ffr := BitVec.ofNat 16 (le b (o + 224) 2) }

def Regs.dump (sve : Bool) (r : Regs) : String := Id.run do
  let mut s := ""
  for k in [0:8] do
    s := s ++ s!"    {if sve then "z" else "v"}{k} {hex r.v[k]!.toNat 32}\n"
  for k in [0:8] do
    s := s ++ s!"    x{k} {hex r.x[k]!.toNat 16}\n"
  if sve then
    s := s ++ "   "
    for k in [0:8] do
      s := s ++ s!" p{k} {hex r.p[k]!.toNat 4}"
    s := s ++ s!"  ffr {hex r.ffr.toNat 4}\n"
  return s ++ s!"    nzcv {hex r.nzcv.toNat 1}  fpsr {hex r.fpsr.toNat 8}\n"

def pc0 : BitVec 64 := 0x10000#64

/-- The model's state holding the inputs, its SVE state at the default vector length, 128 bits. -/
def load (r : Regs) : CpuState Unit Unit := Id.run do
  let mut s : CpuState Unit Unit := { os := (), pc := pc0, pstate := PState.ofBits4 r.nzcv, fpsr := r.fpsr }
  for k in [0:8] do
    s := s.writeVReg128 (BitVec.ofNat 5 k) r.v[k]!
    s := s.writeReg64 (.gpr (BitVec.ofNat 5 k)) r.x[k]!
    s := s.writePReg (BitVec.ofNat 4 k) (r.p[k]!.zeroExtend 256)
  return s.writeFfr (r.ffr.zeroExtend 256)

/-- The registers of the model's state. -/
def store (s : CpuState Unit Unit) : Regs :=
  { v := (Array.range 8).map fun k => s.readVReg128 (BitVec.ofNat 5 k)
    x := (Array.range 8).map fun k => s.readReg64 (.gpr (BitVec.ofNat 5 k))
    nzcv := BitVec.ofBool s.pstate.n ++ BitVec.ofBool s.pstate.z ++ BitVec.ofBool s.pstate.c ++
      BitVec.ofBool s.pstate.v
    fpsr := s.fpsr
    p := (Array.range 8).map fun k => (s.readPReg (BitVec.ofNat 4 k)).truncate 16
    ffr := s.readFfr.truncate 16 }

/-- What differs between the processor's outputs and the model's, one line each. -/
def diffs (sve : Bool) (hw m : Regs) : List String := Id.run do
  let mut out := []
  for k in [0:8] do
    if hw.v[k]! != m.v[k]! then
      out := out ++ [s!"    {if sve then "z" else "v"}{k}: processor {hex hw.v[k]!.toNat 32}  model {hex m.v[k]!.toNat 32}"]
  for k in [0:8] do
    if hw.x[k]! != m.x[k]! then
      out := out ++ [s!"    x{k}: processor {hex hw.x[k]!.toNat 16}  model {hex m.x[k]!.toNat 16}"]
  if hw.nzcv != m.nzcv then
    out := out ++ [s!"    nzcv: processor {hex hw.nzcv.toNat 1}  model {hex m.nzcv.toNat 1}"]
  if hw.fpsr != m.fpsr then
    out := out ++ [s!"    fpsr: processor {hex hw.fpsr.toNat 8}  model {hex m.fpsr.toNat 8}"]
  for k in [0:8] do
    if hw.p[k]! != m.p[k]! then
      out := out ++ [s!"    p{k}: processor {hex hw.p[k]!.toNat 4}  model {hex m.p[k]!.toNat 4}"]
  if hw.ffr != m.ffr then
    out := out ++ [s!"    ffr: processor {hex hw.ffr.toNat 4}  model {hex m.ffr.toNat 4}"]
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

/-- A form's flags, as `native` writes them. -/
def flagSve : Nat := 1
def flagOutside : Nat := 2
def flagNoFeature : Nat := 4
def flagRefused : Nat := 8

structure Tally where
  forms : Nat := 0
  cases : Nat := 0
  bad : Nat := 0
  formsBad : Nat := 0
  undecoded : Nat := 0
  closed : Nat := 0
  notRun : Nat := 0

def Tally.add (t u : Tally) : Tally :=
  { forms := t.forms + u.forms, cases := t.cases + u.cases, bad := t.bad + u.bad,
    formsBad := t.formsBad + u.formsBad, undecoded := t.undecoded + u.undecoded,
    closed := t.closed + u.closed, notRun := t.notRun + u.notRun }

def Tally.line (t : Tally) : String :=
  s!"{t.forms} forms, {t.cases} cases, {t.bad} differ ({t.formsBad} forms)" ++
    (if t.undecoded == 0 then "" else s!", {t.undecoded} forms not decoded") ++
    (if t.closed == 0 then "" else s!", {t.closed} outside the model and refused by it") ++
    (if t.notRun == 0 then "" else s!", {t.notRun} not run on this processor")

public def main (args : List String) : IO UInt32 := do
  let some (path, shown) := (match args with
      | [p] => some (p, 1000000000)
      | [p, n] => some (p, n.toNat!)
      | _ => none)
    | do IO.eprintln "usage: dm_silicon_eval RECORDS [SHOWN]"; return 2
  let h ← IO.FS.Handle.mk path .read
  let head ← readExact h 24
  if String.fromUTF8? (head.extract 0 8) != some "DMCHECK2" then
    IO.eprintln s!"{path}: not native's records"
    return 2
  let nforms := le head 8 4
  let vlBytes := le head 16 4
  let mut families : Array (String × Tally) := #[]
  let mut total : Tally := {}
  let mut lines : Array String := #[]
  for _ in [0:nforms] do
    let fh ← readExact h 20
    let word := le fh 0 4
    let flags := le fh 4 4
    let fam := String.fromUTF8! (← readExact h (le fh 8 4))
    let feat := String.fromUTF8! (← readExact h (le fh 12 4))
    let text := String.fromUTF8! (← readExact h (le fh 16 4))
    let ncases := le (← readExact h 4) 0 4
    let sve := flags &&& flagSve != 0
    let outside := flags &&& flagOutside != 0
    let w : BitVec 32 := BitVec.ofNat 32 word
    let label := s!"{text} ({hex word 8})"
    let (inst?, enc) := match decode w with
      | none => (none, "")
      | some i => (some i, if encode i == some w then "" else "  encode gives another word")
    if sve && ncases > 0 && vlBytes != 16 then
      IO.eprintln s!"{path}: SVE cases at a vector length of {8 * vlBytes} bits, not 128"
      return 2
    let mut bad := 0
    let mut refusedByModel := 0
    for c in [0:ncases] do
      let rec_ ← readExact h (2 * recordSize)
      match inst? with
      | none => pure ()
      | some inst =>
        let inp := Regs.parse rec_ 0
        let hw := Regs.parse rec_ recordSize
        let s := execInstPure inst (load inp)
        let ran := s.status == .Running && s.pc == pc0 + 4#64
        let m := store s
        if outside && !(s.status == .Running) then
          -- an `X` form the model refuses: failing closed, as expected
          refusedByModel := refusedByModel + 1
        else if !ran || !(hw == m) then
          if bad < shown then
            IO.println s!"MISMATCH {label} case {c}"
            unless ran do
              IO.println s!"    the model did not run it: status {repr s.status}, pc {hex s.pc.toNat 16}"
            for d in diffs sve hw m do
              IO.println d
            IO.println s!"  inputs:\n{inp.dump sve}"
          bad := bad + 1
    let modelSays := if inst?.isNone then "the model does not decode it" else "the model decodes it"
    -- An `X` form the model fails closed on: no word, or every case refused by `execInstPure`.
    let closedByModel := outside && ncases > 0 && (inst?.isNone || refusedByModel == ncases)
    let notRun := flags &&& (flagNoFeature ||| flagRefused) != 0
    let mut t : Tally := { forms := 1 }
    let mut verdict := ""
    if notRun then
      t := { t with notRun := 1 }
      let why := if flags &&& flagRefused != 0 then "the processor refused it (SIGILL)"
        else if sve && vlBytes != 0 && vlBytes != 16 then s!"its SVE vector length is {8 * vlBytes} bits, not 128"
        else s!"the processor lacks {feat}"
      verdict := s!"not run: {why}; {modelSays}"
    else if closedByModel then
      t := { t with closed := 1 }
      let how := if inst?.isNone then "does not decode it" else "decodes it, and execInstPure refuses it"
      verdict := s!"{ncases} cases on the processor; outside the model, which {how}"
    else if inst?.isNone then
      t := { t with undecoded := 1 }
      verdict := s!"{ncases} cases on the processor  NOT DECODED"
    else
      let ranCases := ncases - refusedByModel
      t := { t with cases := ranCases, bad := bad, formsBad := if bad == 0 then 0 else 1 }
      let note := if outside then s!"  (an X line, but the model runs it; {refusedByModel} refused)" else ""
      verdict := s!"{ranCases} cases" ++ (if bad == 0 then "" else s!"  {bad} differ") ++ note
    lines := lines.push s!"{fam}\t{label}\t{verdict}{enc}"
    let same := fun (p : String × Tally) => p.1 == fam
    let prev : Tally := match families.find? same with
      | some p => p.2
      | none => {}
    families := match families.findIdx? same with
      | some i => families.set! i (fam, prev.add t)
      | none => families.push (fam, t)
    total := total.add t
  IO.println "\nForms:"
  for l in lines do
    IO.println s!"  {l}"
  IO.println "\nFamilies:"
  for (fam, t) in families do
    IO.println s!"  {fam}: {t.line}"
  IO.println s!"\nAll: {total.line}"
  return if total.bad == 0 && total.undecoded == 0 then 0 else 1
