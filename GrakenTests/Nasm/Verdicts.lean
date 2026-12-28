module

import GrakenTests.Nasm.Support
meta import GrakenTests.Nasm.Support
import Graken.Nasm.AsmText
meta import Graken.Nasm.AsmText

/-!
# The allowed list's verdicts do not depend on the syntax

For every row of the allowed list whose AT&T instance (`instanceOf`) Kraken's parser reads, in every state:
AsmRead's verdict on the AT&T line (as `asm_text` gives it: `classify`, `lexInstr`, `checkInstr`, the forms
marked `allowed`), and `asm_text_nasm`'s verdict (`Graken.Nasm.AsmText.judge`) on the same instruction
written in NASM (Kraken's Intel printing, in NASM syntax, read by Graken's reader), must be the same.
-/

open Lean Meta Elab Term Kraken.X64 Graken.Nasm GrakenTests.Nasm AsmRead

/-- AsmRead's verdict on an AT&T line and Kraken's term for it. -/
meta def attVerdict (allowed : Std.HashSet String) (att : String) (d : Lean.Expr) : Except String Unit := do
  let .instr c ← classify false att | throw "not an instruction line"
  let lx ← lexInstr c.toList
  checkInstr lx d
  unless (formKeys lx).any allowed.contains do throw s!"the form is not allowed: {(formKeys lx).take 3}"

/--
info: 1055 rows: the same verdict in both syntaxes (605 allowed, 450 refused)
different verdicts: 0
no instance Kraken reads: 49: jmpq *r64 (allowed), jmpq *m64 (allowed), callq *r64 (allowed), callq *m64 (allowed), syscall - (never), sysenter - (never), int - (never), int3 - (never), into - (never), rdtsc - (never), rdtscp - (never), rdpmc - (never), hlt - (never), wrmsr - (never), rdmsr - (never), xsetbv - (never), wrfsbase - (never), wrgsbase - (never), rdfsbase - (never), rdgsbase - (never), lgdt - (never), lidt - (never), mov %cr - (never), mov %dr - (never), ldmxcsr - (never), vldmxcsr - (never), fxrstor - (never), fxrstor64 - (never), xrstor - (never), xrstor64 - (never), xrstors - (never), xrstors64 - (never), fldcw - (never), fldenv - (never), frstor - (never), fninit - (never), finit - (never), fnsave - (never), fsave - (never), crc32b - (no-meaning), crc32q - (no-meaning), pcmpistri - (no-meaning), pcmpestri - (no-meaning), vpcmpeqb_zmm - (no-meaning), kmovq - (no-meaning), vpcmpb - (no-meaning), %fs: - (never), .align imm (meaning-not-stepped), .align imm,imm (not-allowed)
-/
#guard_msgs in
run_elab do
  let tsv ← IO.FS.readFile "tools/asmread/allowed-instructions.tsv"
  let allowed := allowedForms tsv
  let mut agree := 0
  let mut allowedBoth := 0
  let mut skipped : Array String := #[]
  let mut differ : Array String := #[]
  for (mn, ops, st) in tsvRows tsv do
    let some att := instanceOf mn ops | skipped := skipped.push s!"{mn} {ops} ({st})"; continue
    let e? ← try some <$> (instantiateMVars (← Kraken.X64.Parser.elabX64 att)) catch _ => pure none
    let some e := e? | skipped := skipped.push s!"{mn} {ops} ({st})"; continue
    let p ← Kraken.X64.Parser.Meta.parse att
    let [.instr i] := p | skipped := skipped.push s!"{mn} {ops} ({st})"; continue
    let some d := AsmRead.singleElem e | throwError "{att}: not one directive"
    let vAtt := attVerdict allowed att d
    let nasm := nasmOfIntel (toString (Kraken.Directive.instr i : Directive))
    let vNasm : Except String Unit := match nasm with
      | .error e => .error s!"no NASM spelling: {e}"
      | .ok l => match parseLineIn { defaultRel := some true } l with
        | .ok [.instr j] => Graken.Nasm.AsmText.judge allowed j (toExpr (Kraken.Directive.instr j : Directive))
        | .ok _ => .error "not one instruction"
        | .error e => .error e
    match vAtt, vNasm with
    | .ok (), .ok () => agree := agree + 1; allowedBoth := allowedBoth + 1
    | .error _, .error _ => agree := agree + 1
    | _, _ => differ := differ.push s!"{att} ({st}): AT&T {repr vAtt}, NASM {repr vNasm}"
  logInfo m!"{agree} rows: the same verdict in both syntaxes ({allowedBoth} allowed, {agree - allowedBoth} refused)\ndifferent verdicts: {differ.size}{String.join (differ.toList.map ("\n  " ++ ·))}\nno instance Kraken reads: {skipped.size}: {", ".intercalate skipped.toList}"
