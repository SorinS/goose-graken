module

public import Graken.Nasm.Read
public import Graken.Nasm.ATT
public import Graken.Nasm.Map
public import AsmRead.Read
public meta import Graken.Nasm.Read
public meta import Graken.Nasm.ATT
public meta import Graken.Nasm.Map
public meta import AsmRead.Read
public meta import Kraken.X64.Parser
public meta import Lean.Elab.Command

/-!
# `asm_text_nasm`: AsmRead for NASM text

```
asm_text_nasm NAME from "MANIFEST" sha256 "<MANIFEST's sha256>" allowed "allowed-instructions.tsv"
asm_text_nasm_open NAME from "..." sha256 "..." allowed "..." outside ["f", ...]
```

does for files of NASM text what Doppio's `asm_text` and `asm_text_open` (`AsmRead/Read.lean`) do for AT&T
text, and declares the same constants: `NAME.fn.<stem>` (each file's code), `NAME.code`, `NAME.rodata`,
`NAME.labels`, `NAME.rodataLabels`, `NAME.fns`, `NAME.lines`, `NAME.rodataLines`, `NAME.manifestSha`,
`NAME.files` (and `NAME.outside`), and `NAME.rodata.<stem>` (each file's table part, below). The MANIFEST
pins each file by its SHA-256 (`<sha256>  <name>.asm`), the stem is the name without `.asm`, and every
instruction must be of a form the allowed list marks `allowed`.

Each line is read by Graken's NASM code reader (`Graken.Nasm.readLine`). Then, for an instruction:

1. its AT&T spelling in AsmRead's conventions (`Graken.Nasm.ATT.attLine`) goes through Kraken's parser, as
   every line of an AT&T file does (AsmRead's `krakenLine`), and Kraken's reading must be the reader's
   value: the declared constant is Kraken's own term, as for AT&T text;
2. AsmRead's own `lexInstr`, `checkInstr` and allowed list (`formKeys`, `allowedForms`) judge that AT&T
   line, with its labels renamed, since the list's key does not depend on them: the verdict is the one
   AsmRead gives for the same instruction written in AT&T.

The conventions of a file are AsmRead's, in NASM's spelling: `bits 64` and `default rel`/`default abs` may
come first, then `section .text` once; `global N` (also `global N:function`), `extern N`; labels alone on
their line (`N:`, `[A-Za-z_][A-Za-z0-9_]*`); instructions; then optionally `section .rodata` once, holding
labels, `align n, db 0` (AT&T's `.p2align`; nasm's plain `align` fills with nops) and `db`/`dw`/`dd`/`dq`
with one number each. A table label is `<function>__<name>`, or declared an object by `static N:data` or
`global N:data` (AT&T's `.type N, @object`). Comments begin with `;`. A `%line` line (nasm's directive for
the source line the next lines come from, which goose-goose is to write; `Graken.Nasm.Lex`) is an empty
line, anywhere: `readLine` and `lexLine` give it nothing. The positions (`NAME.lines`, `NAME.rodataLines`)
and the lines errors name are the file's own lines.

Inside a function, besides AsmRead's `<function>__<name>`, a label may be a NASM local label `.name`, which
is `<function>.name`; its owner is the function before the dot. A plain `nop` only, as in AsmRead's
conventions (a multi-byte `nop dword [rax]` reads as the same Kraken `nop`, but AsmRead refuses its AT&T
spelling `nopl (%rax)`). Blocks (`asm_file`, `files [...]`) are not supported.

**Tables.** Each file's table part (its `section .rodata`) is laid out as nasm lays out the `.rodata` of the
file's object: from its own origin, each `align n, db 0` padding with zeros to a multiple of `n` from there.
The linker places each object's section on its own, at a multiple of the section's alignment (nasm's is the
file's largest `align`, and at least 4), so each part is a fragment of its own, `NAME.rodata.<stem>` (`[]` for
a file without one), which a proof places by its labels as it places `NAME.fn.<stem>`. Where a part lies,
and that it begins at such a multiple, only the linked file says: the byte check (`Graken.ByteCheck`) finds
each part at its labels there and checks it byte for byte, with its alignments. `NAME.rodata` joins the parts
in the MANIFEST's order with nothing between them, as `NAME.code` joins the files' code, and
`NAME.rodataLabels` and `NAME.rodataLines` index it. Doppio's `asm_text` lays out the tables of a set with
one offset across its files, as if they were one object: the two give the same tables when at most one file
of the set has a table part.

Adapted from Doppio's `AsmRead/Read.lean` (github.com/leanprover/doppio, commit 519cff1, Apache License
2.0): `elabAsmTextWith`'s reading loop takes NASM lines, and its checks of labels and targets and its
declarations follow `elabAsmTextWith`'s, changed for NASM's local labels and file names, and changed by
Graken to lay out each file's table part from its own origin and declare it on its own, where
`elabAsmTextWith` lays out the tables of a set with one offset. AsmRead's helpers are called, not copied,
and its files are unchanged.
-/

open Kraken.X64

@[expose] public section

namespace Graken.Nasm.AsmText

open Lean Elab Command Term Meta AsmRead

/-- A function label: no `__`, no `.`. -/
meta def isFnLabel (n : String) : Bool := (n.splitOn "__").length == 1 && (n.splitOn ".").length == 1

/-- The function a label belongs to: what stands before its first `__` or `.`. -/
meta def ownerOf (n : String) : String :=
  let a := (n.splitOn "__").head!
  let b := (n.splitOn ".").head!
  if a.length ≤ b.length then a else b

/-- `[A-Za-z_][A-Za-z0-9_]*`, or a NASM local label: `.` and such a name. -/
meta def isLabelSpelling (s : String) : Bool :=
  isName s.toList || (s.startsWith "." && isName (s.drop 1).toString.toList)

meta def parseManifestNasm (text : String) : Except String (List (String × String)) := do
  let mut out := #[]
  for l in text.splitOn "\n" do
    if l.isEmpty then continue
    match l.splitOn "  " with
    | [h, n] =>
      unless h.length == 64 && h.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
        throw s!"MANIFEST: bad sha256 '{h}'"
      unless n.endsWith ".asm" && isName ((n.dropEnd 4).toString.toList) do
        throw s!"MANIFEST: bad file name '{n}' (a plain name <function>.asm in the MANIFEST's directory)"
      out := out.push (n, h)
    | _ => throw s!"MANIFEST: bad line '{l}' (want '<sha256>  <name>')"
  if out.isEmpty then throw "MANIFEST: no file"
  return out.toList

/-- A line of a NASM file: what AsmRead's conventions make of it, as the `Line` of its AT&T spelling,
with the reader's directive for a label, an instruction or a data word. -/
structure NLine where
  line : Line
  dir : Option Directive := none

meta def log2? (n : Nat) : Option Nat := (List.range 7).find? (fun k => 2 ^ k == n)

/-- Classify one NASM line in the state `st` (`inRodata`: the file's table part has begun). -/
meta def classifyNasm (inRodata : Bool) (st : Graken.Nasm.State) (raw : String) :
    Except String (NLine × Graken.Nasm.State) := do
  let cs := raw.toList
  if cs.any (fun c => c.toNat > 127 || c == '\r' || (c.toNat < 32 && c != '\t')) then
    throw "only printable ASCII, blanks and tabs (no CR, no other control character)"
  let (items, st') ← Graken.Nasm.readLine st raw
  let toks ← Graken.Nasm.lexLine raw
  let nl ← match items with
    | [] => pure { line := .blank }
    | [.section ".text"] => pure { line := .text }
    | [.section ".rodata"] => pure { line := .rodata }
    | [.section n] => throw s!"only 'section .text' and 'section .rodata' are allowed, not '{n}'"
    | [.bits _] => pure { line := .meta_ "bits 64" }
    | [.default r] => pure { line := .meta_ (if r then "default rel" else "default abs") }
    | [.global n k] =>
      unless isName n.toList do throw s!"bad 'global': '{n}'"
      match k with
      | none | some "function" => pure { line := .meta_ s!".globl {n}" }
      | _ => pure { line := .meta_ s!".type {n}, @object" }
    | [.static n k] =>
      unless isName n.toList do throw s!"bad 'static': '{n}'"
      match k with
      | some "data" | some "object" => pure { line := .meta_ s!".type {n}, @object" }
      | _ => pure { line := .meta_ s!"static {n}" }
    | [.extern n] =>
      unless isName n.toList do throw s!"bad 'extern': '{n}'"
      pure { line := .meta_ s!"extern {n}" }
    | [.label full] =>
      match toks with
      | [.ident n, .sym ":"] =>
        unless isLabelSpelling n do
          throw s!"bad label '{n}:' (a name [A-Za-z_][A-Za-z0-9_]*, or a local label '.' and such a name, followed by ':', alone on its line)"
        pure { line := .label full, dir := some (.label full) }
      | _ => throw "a label stands alone on its line"
    | [.instr i] =>
      if inRodata then throw "an instruction in the table part"
      if let .regular _ _ .nop := i then
        if toks.length > 1 then throw "only a plain 'nop' is allowed (AsmRead refuses the multi-byte nop's AT&T spelling)"
      pure { line := .instr (Graken.Nasm.ATT.attLine i), dir := some (.instr i) }
    | [.word k c] =>
      unless inRodata do throw s!"'{(Graken.Nasm.ATT.dataLine k c).splitOn " " |>.head!}' data only in the table part ('section .rodata')"
      let .int64 v := c | throw "a data word holds ONE number here (no label)"
      unless dataRange k v.toInt do throw s!"value {v} does not fit {k} bytes"
      pure { line := .data k v.toInt (Graken.Nasm.ATT.dataLine k c), dir := some (.word k c) }
    | [.align n f] =>
      unless inRodata do throw "'align' only in the table part ('section .rodata'); no alignment in code"
      unless f == 0 do throw "'align n, db 0' in the table part (nasm's plain align fills with nops; AT&T's .p2align with zeros)"
      match log2? n with
      | some k => pure { line := .p2align k }
      | none => throw s!"'align {n}': an alignment of 2^k bytes with k in 0..6"
    | .label _ :: _ => throw "a label stands alone on its line"
    | _ => throw "data takes ONE number per line"
  return (nl, st')

/-- The jump and call targets of an instruction (true: a call). -/
meta def targetsOf : Directive → List (Bool × String)
  | .instr (.regular _ _ op) =>
    match op with
    | .jcc _ l | .jrcxz l | .loop _ l => [(false, l)]
    | .jmp (.rel (.sub (.label l) .after_current_instruction)) => [(false, l)]
    | .call (.rel (.sub (.label l) .after_current_instruction)) => [(true, l)]
    | _ => []
  | _ => []

/-- The labels of the RIP-relative operands of an instruction's AT&T line (`label(%rip)`). -/
meta def ripsOf (att : String) : List String :=
  let parts := att.splitOn "(%rip)"
  (parts.dropLast).filterMap fun p =>
    let lbl := String.ofList (p.toList.reverse.takeWhile (fun c => c.isAlphanum || c == '_' || c == '.')).reverse
    if lbl.isEmpty then none else some lbl

/-- The instruction with every label named `L`: AsmRead's lexer and allowed list judge its form, which
its labels' names do not change (and a NASM local label, `f.x`, is no name its lexer takes). -/
meta def keyInstr (i : Instr) : Instr := Graken.Nasm.mapInstr (Graken.Nasm.ConstMap.rename (fun _ => "L")) i

/-- **AsmRead's judgement of an instruction read from NASM**: the AT&T line of `i` (its labels renamed)
through AsmRead's `lexInstr`, `checkInstr` (with `d`, Kraken's term for `i`) and allowed list. -/
meta def judge (allowedSet : Std.HashSet String) (i : Instr) (d : Lean.Expr) : Except String Unit := do
  let lx ← lexInstr (Graken.Nasm.ATT.attLine (keyInstr i)).toList
  checkInstr lx d
  unless (formKeys lx).any allowedSet.contains do
    throw s!"the form is not allowed: {(formKeys lx).take 3}"

syntax (name := asmTextNasm) "asm_text_nasm " ident &" from " str &" sha256 " str &" allowed " str : command

syntax (name := asmTextNasmOpen) "asm_text_nasm_open " ident &" from " str &" sha256 " str &" allowed " str
  &" outside " "[" str,+ "]" : command

meta def elabAsmTextNasmWith (stx : Syntax) (outside : Option (Array String)) : CommandElabM Unit := do
  let cmd := if outside.isSome then "asm_text_nasm_open" else "asm_text_nasm"
  let s : Ident := ⟨stx[1]⟩
  let path : StrLit := ⟨stx[3]⟩
  let pin : StrLit := ⟨stx[5]⟩
  let apath : StrLit := ⟨stx[7]⟩
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "{cmd}: no directory for {← getFileName}"
  let mpath := dir / path.getString
  let mdir := mpath.parent.getD dir
  let mbytes ← readBytes mpath
  let msha := Sha256.hex mbytes
  unless msha == pin.getString do
    throwErrorAt pin "{cmd}: {mpath}: the MANIFEST's sha256 is {msha}, the pin says {pin.getString}"
  let some mtext := String.fromUTF8? mbytes | throwErrorAt path "{cmd}: {mpath}: not UTF-8"
  let files ← match parseManifestNasm mtext with
    | .ok fs => pure fs
    | .error e => throwErrorAt path "{cmd}: {mpath}: {e}"
  let base := (← getCurrNamespace) ++ s.getId
  let abytes ← readBytes (dir / apath.getString)
  let some atext := String.fromUTF8? abytes | throwErrorAt apath "{cmd}: the allowed list is not UTF-8"
  let allowedSet := allowedForms atext
  if allowedSet.isEmpty then throwErrorAt apath "{cmd}: the allowed list has no allowed form"
  liftTermElabM do
    -- each file: its stem, its name, its code
    let mut fileCode : Array (String × String × Array Made) := #[]
    let mut rodata : Array Made := #[]
    let mut objects : Std.HashSet (String × String) := {}
    -- the targets and the RIP-relative labels of each instruction, by its position
    let mut flow : Std.HashMap (String × Nat) (List (Bool × String) × List String) := {}
    for (fname, fsha) in files do
      let fpath := mdir / fname
      let bytes ← readBytes fpath
      let h := Sha256.hex bytes
      unless h == fsha do throwError "{cmd}: {fpath}: sha256 is {h}, the MANIFEST says {fsha}"
      let some text := String.fromUTF8? bytes | throwError "{cmd}: {fpath}: not UTF-8"
      let mut phase : Nat := 0
      let mut code : Array Made := #[]
      let mut ln : Nat := 0
      let mut st : Graken.Nasm.State := {}
      -- the offset in the file's own table part: nasm lays out each object's .rodata from 0 (`align` pads to a
      -- multiple from the section's start), and the linker places each object's section at a multiple of its
      -- alignment, so no file's padding depends on another's
      let mut rodataOff : Nat := 0
      for raw in text.splitOn "\n" do
        ln := ln + 1
        let at_ := s!"{fname}:{ln}"
        let written := String.ofList (trim (Graken.Nasm.stripComment raw.toList))
        let (nl, st') ← match classifyNasm (phase == 2) st raw with
          | .ok r => pure r
          | .error e => throwError "{cmd}: {at_}: {e}"
        st := st'
        match nl.line with
        | .blank => pure ()
        | .text =>
          unless phase == 0 do throwError "{cmd}: {at_}: 'section .text' once, before the code"
          phase := 1
        | .rodata =>
          unless phase == 1 do throwError "{cmd}: {at_}: 'section .rodata' once, after the code"
          phase := 2
        | .meta_ m =>
          if phase == 0 && !(m.startsWith "bits" || m.startsWith "default") then
            throwError "{cmd}: {at_}: 'section .text' must come first (after 'bits 64' and 'default')"
          if m.startsWith ".type" && m.endsWith "@object" then
            let n := String.ofList ((((m.drop 5).toString.splitOn ",").head!).toList.filter (fun c => c != ' ' && c != '\t'))
            objects := objects.insert (fname, n)
        | .p2align n =>
          let pad := (2 ^ n - rodataOff % 2 ^ n) % 2 ^ n
          if pad > 0 then
            rodata := rodata.push { expr := zeroBytes pad, file := fname, line := ln, what := nl.line }
            rodataOff := rodataOff + pad
        | .label _ | .instr _ | .data _ _ _ =>
          if phase == 0 then throwError "{cmd}: {at_}: 'section .text' must come first"
          let src := match nl.line with
            | .label nm => nm ++ ":" | .instr c => c | .data _ _ c => c | _ => ""
          let d ← match nl.line with
            | .data 1 v c =>
              match byteWord v c with
              | .ok e => pure e
              | .error e => throwError "{cmd}: {at_}: '{written}': {e}"
            | _ => tryCatchRuntimeEx (withCurrHeartbeats (krakenLine src)) fun e => do
                throwError "{cmd}: {at_}: Kraken's parser refuses the AT&T spelling '{src}' of '{written}': {← e.toMessageData.toString}"
          match nl.line with
          | .label nm =>
            unless d.isAppOfArity ``Kraken.Directive.label 3 && d.appArg! == toExpr nm do
              throwError "{cmd}: {at_}: Kraken did not read '{src}' as the label {nm}"
          | .data k _ _ =>
            unless d.isAppOfArity ``Kraken.Directive.word 4 && d.appFn!.appArg! == toExpr k do
              throwError "{cmd}: {at_}: Kraken did not read '{src}' as a {k}-byte word"
            rodataOff := rodataOff + k
          | .instr att =>
            let some dv := nl.dir | throwError "{cmd}: {at_}: no directive"
            unless d == toExpr dv do
              throwError "{cmd}: {at_}: Kraken reads the AT&T spelling '{att}' of '{written}' as another instruction"
            let .instr i := dv | throwError "{cmd}: {at_}: not an instruction"
            match judge allowedSet i d with
            | .ok () => pure ()
            | .error e => throwError "{cmd}: {at_}: '{written}' (in AT&T: '{att}'): {e}"
            flow := flow.insert (fname, ln) (targetsOf dv, ripsOf att)
          | _ => pure ()
          let m : Made := { expr := d, file := fname, line := ln, what := nl.line }
          if phase == 2 then rodata := rodata.push m else code := code.push m
      if phase == 0 then throwError "{cmd}: {fname}: no 'section .text'"
      fileCode := fileCode.push ((fname.dropEnd 4).toString, fname, code)
    -- the labels: defined once; function labels own the others; jumps, calls and tables name labels of the set
    let allCode := fileCode.flatMap (·.2.2)
    let codeLabels := allCode.filterMap (fun m => match m.what with | .label n => some n | _ => none)
    let roLabels := rodata.filterMap (fun m => match m.what with | .label n => some n | _ => none)
    let mut seen : Std.HashSet String := {}
    for n in codeLabels ++ roLabels do
      if seen.contains n then throwError "{cmd}: the label {n} is defined twice"
      seen := seen.insert n
    let fnLabels := codeLabels.filter isFnLabel
    let fnSet : Std.HashSet String := Std.HashSet.ofArray fnLabels
    let codeSet : Std.HashSet String := Std.HashSet.ofArray codeLabels
    let roSet : Std.HashSet String := Std.HashSet.ofArray roLabels
    let outSet : Std.HashSet String := Std.HashSet.ofArray (outside.getD #[])
    if let some os := outside then
      if outSet.size != os.size then throwError "{cmd}: a name is listed twice after 'outside'"
      for n in os do
        if seen.contains n then throwError "{cmd}: '{n}' is listed after 'outside' but defined in the set"
        unless isFnLabel n do throwError "{cmd}: '{n}' is listed after 'outside' but is not a function name"
    let mut called : Std.HashSet String := {}
    let mut roOf : Std.HashMap String (Array Made) := {}
    for m in rodata do
      roOf := roOf.insert m.file ((roOf.getD m.file #[]).push m)
    for (_, fname, ms) in fileCode do
      let own : Std.HashSet String := Std.HashSet.ofArray <|
        ms.filterMap (fun m => match m.what with | .label n => if fnSet.contains n then some n else none | _ => none)
      for (m, ro) in ms.map (·, false) ++ (roOf.getD fname #[]).map (·, true) do
        if let .label n := m.what then
          unless own.contains (ownerOf n) || (ro && objects.contains (m.file, n)) do
            if ro then
              throwError "{cmd}: {m.file}:{m.line}: the table label {n} is not <function>__<name> or <function>.<name> of a function of this file, nor a table declared 'static {n}:data' in it"
            throwError "{cmd}: {m.file}:{m.line}: the label {n} is not <function>__<name> or <function>.<name> of a function of this file"
      for m in ms do
        if let .instr _ := m.what then
          let (targets, rips) := flow.getD (m.file, m.line) ([], [])
          for (isCall, l) in targets do
            if isCall then
              if outSet.contains l then called := called.insert l
              else unless fnSet.contains l do
                throwError "{cmd}: {m.file}:{m.line}: 'call {l}': not a function label of the set{if outside.isSome then " and not listed after 'outside'" else ""}"
            else if outSet.contains l && !codeSet.contains l then called := called.insert l
            else unless codeSet.contains l do
              throwError "{cmd}: {m.file}:{m.line}: jump to {l}: no such label in the code{if outside.isSome then " and not listed after 'outside'" else ""}"
          for l in rips do
            unless roSet.contains l do throwError "{cmd}: {m.file}:{m.line}: '[rel {l}]': no such table label"
    -- the declarations, as AsmRead's
    let dirTy := Lean.mkConst ``Directive
    let strNat := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) (Lean.mkConst ``String) (Lean.mkConst ``Nat)
    let posE (m : Made) : Lean.Expr := toExpr (m.file, m.line)
    let mut fnConsts : Array Lean.Expr := #[]
    for (stem, _, ms) in fileCode do
      let n := base ++ `fn ++ Name.mkSimple stem
      declareList n dirTy (ms.map (·.expr))
      fnConsts := fnConsts.push (Lean.mkConst n)
    declare (base ++ `code) progType (joinBalanced dirTy fnConsts)
    -- each file's table part, a fragment of its own as its object's section is, and all of them in the
    -- MANIFEST's order, as `code` joins the files' code
    let mut roConsts : Array Lean.Expr := #[]
    for (stem, fname, _) in fileCode do
      let n := base ++ `rodata ++ Name.mkSimple stem
      declareList n dirTy ((roOf.getD fname #[]).map (·.expr))
      roConsts := roConsts.push (Lean.mkConst n)
    declare (base ++ `rodata) (mkApp (Lean.mkConst ``List [Level.zero]) dirTy) (joinBalanced dirTy roConsts)
    let idxOf (xs : Array Made) : Array (String × Nat) := Id.run do
      let mut out := #[]
      for h : k in [0:xs.size] do
        if let .label n := xs[k].what then out := out.push (n, k)
      return out
    declareList (base ++ `labels) strNat ((idxOf allCode).map toExpr)
    declareList (base ++ `rodataLabels) strNat ((idxOf rodata).map toExpr)
    let mut fns : Array (String × Nat × Nat) := #[]
    let starts := (idxOf allCode).filter (fun (n, _) => fnSet.contains n)
    for h : k in [0:starts.size] do
      let (n, i) := starts[k]
      let j := if k + 1 < starts.size then starts[k + 1]!.2 else allCode.size
      fns := fns.push (n, i, j)
    declareList (base ++ `fns) (toTypeExpr (String × Nat × Nat)) (fns.map toExpr)
    declareList (base ++ `lines) strNat (allCode.map posE)
    declareList (base ++ `rodataLines) strNat (rodata.map posE)
    declare (base ++ `manifestSha) (Lean.mkConst ``String) (toExpr msha)
    if let some os := outside then
      for n in os do
        unless called.contains n do throwError "{cmd}: '{n}' is listed after 'outside' but no file calls it or jumps to it"
      declareList (base ++ `outside) (Lean.mkConst ``String) (os.map toExpr)
    declareList (base ++ `files) (toTypeExpr (String × String)) (files.toArray.map toExpr)

@[command_elab asmTextNasm] meta def elabAsmTextNasm : CommandElab := fun stx =>
  elabAsmTextNasmWith stx none

@[command_elab asmTextNasmOpen] meta def elabAsmTextNasmOpen : CommandElab := fun stx => do
  let names := (stx[10].getSepArgs.map fun a => (⟨a⟩ : StrLit).getString)
  elabAsmTextNasmWith stx (some names)

end Graken.Nasm.AsmText
