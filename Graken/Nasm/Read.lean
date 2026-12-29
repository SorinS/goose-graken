module

public import Graken.Nasm.Instr

/-!
# NASM programs

A NASM text, line by line, to Kraken's `Program`: the directives Kraken's AT&T parser gives for the same
program in AT&T syntax. A line is empty, a label (`name:`; nasm's label without a colon draws a warning
and is refused), a directive, or an instruction, which may follow a label on the same line. A `%line`
line (nasm's directive for the source line that the next lines come from, `Graken.Nasm.Lex`) is an
empty line: it has no item, and the line numbers the reader gives are the file's own lines.

| NASM | Kraken | AT&T |
|---|---|---|
| `name:` | `Directive.label "name"` | `name:` |
| `.x:` after `f:` | `Directive.label "f.x"` (nasm's local label, as its symbol table names it) | `f.x:` |
| an instruction | `Directive.instr i` | the instruction |
| `db v` / `dw v` / `dd v` / `dq v` | `Directive.word 1/2/4/8 c`, one per value | `.byte`/`.short`/`.long`/`.quad` |
| `align n` / `align n, db b` | `Directive.align n (some 0x90)` / `(some b)` (nasm fills with `nop`, `0x90`) | `.align n, 0x90` / `.align n, b` |
| `section`, `global`, `extern`, `static`, `bits 64`, `default rel`/`abs` | none: no bytes; kept as `Item`s for AsmRead | `.text`, `.globl`, ... |

`bits 64` (or `use64`) is accepted and other modes refused: Kraken reads 64-bit code, which is nasm's
default for `-f elf64` (for `-f bin` the file must say `bits 64`). `default rel`/`default abs` decide what
`[label]` means. Refused, with a message: `times`, `equ`, `org`, `res*`, `incbin`, `alignb`, `struc`, the
preprocessor and macros, sections with attributes, and the data sizes Kraken's parser has no directive for
(`dt`, `do`, `dy`, `dz`).

No Kraken directive comes from NASM's `.nop`/`.nops` (GNU directives) or `.align n` without a fill (GNU
fills code with multi-byte nops, which nasm's `align` does not write).
-/

@[expose] public section

namespace Graken.Nasm

open Kraken.X64

/-- What a line holds, in order. -/
inductive Item where
  | label (name : String)
  | instr (i : Instr)
  | word (bytes : Nat) (c : ConstExpr)
  | align (n : Nat) (fill : Nat)
  | section (name : String)
  | global (name : String) (kind : Option String)
  | static (name : String) (kind : Option String)
  | extern (name : String)
  | bits (n : Nat)
  | default (rel : Bool)
  deriving Repr, BEq

/-- The Kraken directive of an item, if it has one. -/
def Item.directive? : Item → Option Directive
  | .label n => some (.label n)
  | .instr i => some (.instr i)
  | .word k c => some (.word k c)
  | .align n f => some (.align n (some f))
  | _ => none

def isPow2 (n : Nat) : Bool := n > 0 && (n &&& (n - 1)) == 0

def dataSize? (s : String) : Option Nat :=
  match lower s with
  | "db" => some 1 | "dw" => some 2 | "dd" => some 4 | "dq" => some 8 | _ => none

/-- The names nasm's directives and keywords take, which the reader refuses with a reason. -/
def refusedWords : List (String × String) := [
  ("times", "'times' is not supported: write the lines out"),
  ("equ", "'equ' is not supported: write the number"),
  ("org", "'org' is not supported"),
  ("incbin", "'incbin' is not supported"),
  ("alignb", "'alignb' is not supported: write align n, db 0"),
  ("struc", "'struc' is not supported"), ("istruc", "'istruc' is not supported"),
  ("common", "'common' is not supported"), ("cpu", "'cpu' is not supported"),
  ("float", "'float' is not supported"), ("warning", "'warning' is not supported"),
  ("dt", "'dt' (10 bytes) has no Kraken directive"), ("do", "'do' (16 bytes) has no Kraken directive"),
  ("dy", "'dy' (32 bytes) has no Kraken directive"), ("dz", "'dz' (64 bytes) has no Kraken directive"),
  ("resb", "'resb' is not supported"), ("resw", "'resw' is not supported"),
  ("resd", "'resd' is not supported"), ("resq", "'resq' is not supported"),
  ("rest", "'rest' is not supported"), ("reso", "'reso' is not supported"),
  ("resy", "'resy' is not supported"), ("resz", "'resz' is not supported")]

/-- The prefixes nasm writes before a mnemonic. The reader takes `rep` and `a32` (`Instr` has no others). -/
def prefixWords : List String :=
  ["rep", "repe", "repz", "repne", "repnz", "lock", "a16", "a32", "a64", "o16", "o32", "o64",
   "xacquire", "xrelease", "bnd", "nobnd", "wait", "rex", "evex", "vex", "vex2", "vex3"]

/-- A symbol name in a directive: an identifier. -/
def symName (t : Tok) : Except String String :=
  match t with
  | .ident s => if isRegName s then throw s!"'{s}' is a register" else pure s
  | t => throw s!"expected a name, not '{t.show}'"

def checkLabelName (s : String) : Except String Unit := do
  if isRegName s then throw s!"'{s}' is a register, not a label"
  let _ ← resolveLabel none s
  if s.startsWith ".." then throw s!"'{s}': nasm's special labels are not supported"

/-- `global name`, `global name:function`, `global name:data`, `static name:data`, `extern name`. -/
def symDirective (word : String) (ts : List Tok) : Except String Item := do
  match ts with
  | [n] =>
    let n ← symName n
    match word with
    | "global" => return .global n none
    | "static" => return .static n none
    | _ => return .extern n
  | [n, .sym ":", .ident k] =>
    let n ← symName n
    let k := lower k
    unless ["function", "data", "object"].contains k do throw s!"the symbol type '{k}' is not supported (function, data, object)"
    match word with
    | "global" => return .global n (some k)
    | "static" => return .static n (some k)
    | _ => throw "'extern' takes a name only"
  | _ => throw s!"'{word}' takes one name (and for global and static a type: name:function, name:data)"

/-- The items of one line of NASM text, read in the state `st`, and the state after it. -/
partial def readLine (st : State) (line : String) : Except String (List Item × State) := do
  let ts ← lexLine line
  -- nasm's primitive form `[bits 64]`, `[section .text]`, ...
  let ts := match ts with
    | .sym "[" :: rest@(.ident w :: _) =>
      if rest.getLast? == some (.sym "]") && ["bits", "default", "section", "segment", "global", "extern", "static"].contains (lower w)
      then rest.dropLast else ts
    | _ => ts
  go st ts []
where
  go (st : State) (ts : List Tok) (acc : List Item) : Except String (List Item × State) := do
    match ts with
    | [] => return (acc.reverse, st)
    | .ident n :: .sym ":" :: rest =>
      checkLabelName n
      let n' := if n.startsWith "$" then (n.drop 1).toString else n
      let full ← resolveLabel st.scope n'
      let st := if n'.startsWith "." then st else { st with scope := some n' }
      go st rest (.label full :: acc)
    | .ident w :: rest =>
      let lw := lower w
      if let some msg := refusedWords.lookup lw then throw msg
      if let .ident w2 :: _ := rest then
        if lower w2 == "equ" then throw "'equ' is not supported: write the number"
        if let some _ := dataSize? w2 then throw s!"a label before data needs a colon: '{w}:'"
      match lw with
      | "bits" =>
        match rest with
        | [.num 64] => return ((.bits 64 :: acc).reverse, st)
        | [.num n] => throw s!"'bits {n}': Kraken reads 64-bit code only"
        | _ => throw "'bits' takes 64"
      | "use64" => if rest.isEmpty then return ((.bits 64 :: acc).reverse, st) else throw "'use64' takes nothing"
      | "use16" | "use32" => throw s!"'{lw}': Kraken reads 64-bit code only"
      | "default" =>
        match rest with
        | [.ident k] =>
          match lower k with
          | "rel" => return ((.default true :: acc).reverse, { st with defaultRel := some true })
          | "abs" => return ((.default false :: acc).reverse, { st with defaultRel := some false })
          | k => throw s!"'default {k}' is not supported (rel, abs)"
        | _ => throw "'default' takes rel or abs"
      | "section" | "segment" =>
        match rest with
        | [.ident n] => return ((.section n :: acc).reverse, st)
        | .ident _ :: _ => throw "section attributes are not supported: write the section's name only"
        | _ => throw s!"'{lw}' takes a name"
      | "global" | "extern" | "static" => return ((← symDirective lw rest) :: acc |>.reverse, st)
      | "align" =>
        let parts := splitOperands rest
        let (nExpr, fill) ← match parts with
          | [e] => pure (e, none)
          | [e, [.ident d, f]] =>
            if lower d == "db" then pure (e, some f) else throw "'align n, db b' is the only fill supported"
          | [e, [.ident k]] =>
            if lower k == "nop" then pure (e, none) else throw "'align n, db b' is the only fill supported"
          | _ => throw "'align' takes a number, and optionally a fill 'db b'"
        let n ← (← parseExpr nExpr).eval
        unless isPow2 n do throw s!"'align {n}': the alignment must be a power of 2"
        let fillV ← match fill with
          | none => pure 0x90
          | some (.num b) => if b < 256 then pure b else throw s!"the fill byte {b} does not fit a byte"
          | some t => do
            let v ← (← parseExpr [t]).eval
            if v < 256 then pure v else throw s!"the fill byte {v} does not fit a byte"
        return ((.align n fillV :: acc).reverse, st)
      | _ =>
        if let some k := dataSize? lw then
          if rest.isEmpty then throw s!"'{lw}' takes values"
          let mut out := acc
          for v in splitOperands rest do
            match v with
            | [.str s] =>
              if k == 1 then
                for c in s.toList do out := .word 1 (.int64 (Int64.ofNat c.toNat)) :: out
              else
                if s.length > k then throw s!"the string '{s}' is longer than one '{lw}' unit"
                out := .word k (.int64 (Int64.ofNat (← charValue s))) :: out
            | v =>
              let c ← (← parseExpr v).toConst isRegName st.scope
              if let .int64 i := c then
                let x := i.toInt
                let ok := if k == 8 then true else -(2 ^ (8 * k - 1) : Int) ≤ x && x < 2 ^ (8 * k)
                unless ok do throw s!"the value {x} does not fit '{lw}' ({k} bytes)"
              out := .word k c :: out
          return (out.reverse, st)
        -- an instruction: prefixes, the mnemonic, the operands
        let mut pfx : List String := []
        let mut cur := ts
        repeat
          match cur with
          | .ident p :: more@(.ident _ :: _) =>
            if prefixWords.contains (lower p) then
              pfx := pfx ++ [lower p]
              cur := more
            else break
          | _ => break
        match cur with
        | .ident mn :: opTs =>
          if prefixWords.contains (lower mn) then throw s!"the prefix '{mn}' stands before no instruction"
          let opds ← if opTs.isEmpty then pure [] else (splitOperands opTs).mapM parseOperand
          let i ← readInstr st pfx mn opds
          return ((.instr i :: acc).reverse, st)
        | _ => throw "expected an instruction"
    | t :: _ => throw s!"unexpected '{t.show}' at the start of a line"

/-- The items of a NASM text with their line numbers, or the first error, with its line: the text's own
lines, from 1, whatever its `%line` directives say. -/
def readText (text : String) : Except String (Array (Nat × Item)) := do
  let mut st : State := {}
  let mut out : Array (Nat × Item) := #[]
  let mut n := 0
  for line in text.splitOn "\n" do
    n := n + 1
    match readLine st line with
    | .ok (items, st') =>
      st := st'
      for i in items do out := out.push (n, i)
    | .error e => throw s!"line {n}: {e}"
  return out

/-- **The Kraken program of a NASM text**: its labels, instructions, data and alignments, in order. -/
def parseProgram (text : String) : Except String Program := do
  return (← readText text).toList.filterMap (·.2.directive?)

/-- The directives of one line read alone (with `default rel` written or not). -/
def parseLineIn (st : State) (line : String) : Except String (List Directive) := do
  let (items, _) ← readLine st line
  return items.filterMap Item.directive?

end Graken.Nasm
