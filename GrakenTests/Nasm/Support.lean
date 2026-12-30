module

public import Graken.Nasm
public import Graken.Nasm.Map
public import Kraken.X64.Parser
public import Kraken.X64.PrintIntel

/-!
# Support for the NASM code reader's tests

* `nasmOfIntel`: a line of Kraken's Intel printer (`Kraken/X64/PrintIntel.lean`, GNU-flavoured Intel) in
  NASM syntax: `QWORD PTR [x]` is `qword [x]`, `OFFSET L` is `L`, `[rip+L]` is `[rel L]`, an address of
  no register is `[abs x]`, one of an index and no base is `[nosplit ...]` (nasm would otherwise rewrite
  it), `addr32` is `a32`, the GNU data directives are `db`/`dw`/`dd`/`dq`, `.align n, b` is
  `align n, db b`, and `vmovdqu`/`vmovdqa` of zmm registers are nasm's `vmovdqu64`/`vmovdqa64`. Where NASM
  has no spelling it says why.
* `instanceOf`: an AT&T line for a row of the allowed list (`tools/asmread/allowed-instructions.tsv`).
* `renameDots`: Kraken's labels beginning with a dot renamed (in NASM they would be local labels).
-/

@[expose] public section

namespace GrakenTests.Nasm

open Kraken.X64 Graken.Nasm

/-- Split at the `+` outside parentheses. -/
def splitTopPlus (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur : String := ""
  let mut depth : Nat := 0
  for c in s.toList do
    if c == '+' && depth == 0 then
      out := out.push cur
      cur := ""
    else
      if c == '(' then depth := depth + 1
      if c == ')' then depth := depth - 1
      cur := cur.push c
  return (out.push cur).toList

def hasLetter (s : String) : Bool := s.any (fun c => c.isAlpha || c == '_' || c == '.')

/-- The inside of one of Kraken's Intel addresses (`base+index*scale+disp`, the displacement always
printed) in NASM syntax. -/
def nasmMem (inner : String) : Except String String := do
  let parts := splitTopPlus inner
  let disp := parts.getLast?.getD "0"
  let regs := parts.dropLast
  let isRspIdx (r : String) := r.startsWith "rsp*" || r.startsWith "esp*"
  match regs with
  | ["rip"] =>
    if hasLetter disp then return s!"[rel {disp}]"
    throw "a numeric RIP-relative displacement: nasm has no rip register, and [rel n] is absolute"
  | [] => return s!"[abs {disp}]"
  | [r] =>
    if r.contains '*' then
      if isRspIdx r then throw "rsp as an index"
      return s!"[nosplit {r}+{disp}]"
    return s!"[{r}+{disp}]"
  | [b, i] =>
    if isRspIdx i then throw "rsp as an index"
    return s!"[{b}+{i}+{disp}]"
  | _ => throw s!"unexpected address [{inner}]"

/-- Rewrite every `[...]` of a line. -/
partial def rewriteMems (s : List Char) (acc : String := "") : Except String String := do
  match s with
  | [] => return acc
  | '[' :: rest =>
    let inner := rest.takeWhile (· != ']')
    let after := rest.drop (inner.length + 1)
    rewriteMems after (acc ++ (← nasmMem (String.ofList inner)))
  | c :: rest => rewriteMems rest (acc.push c)

/-- A line of Kraken's Intel printer in NASM syntax, or why NASM has none. -/
def nasmOfIntel (line : String) : Except String String := do
  let s := line
  let dataDir : List (String × String) := [(".byte ", "db "), (".short ", "dw "), (".long ", "dd "), (".quad ", "dq ")]
  for (g, n) in dataDir do
    if s.startsWith g then return n ++ (s.drop g.length).toString
  if s.startsWith ".align " then
    match ((s.drop 7).toString.splitOn ", ") with
    | [a, p] => return s!"align {a}, db {p}"
    | _ => throw ".align with no fill: GNU fills code with multi-byte nops, nasm's align does not"
  if s.startsWith ".nop" then throw s!"'{s}' is a GNU directive with no NASM spelling"
  if s.endsWith ":" then return s
  if (s.splitOn "addr16 ").length > 1 then throw "a 16-bit address (addr16) does not exist in 64-bit mode"
  if s.startsWith "jcxz " then throw "jcxz (a 16-bit address) does not exist in 64-bit mode"
  let s := s.replace "addr32 " "a32 "
  let s := s.replace "ZMMWORD PTR " "zword " |>.replace "YMMWORD PTR " "yword " |>.replace "XMMWORD PTR " "oword "
  let s := s.replace "QWORD PTR " "qword " |>.replace "DWORD PTR " "dword " |>.replace "WORD PTR " "word "
  let s := s.replace "BYTE PTR " "byte "
  let s := s.replace "OFFSET " ""
  let s ← rewriteMems s.toList
  let s := if (s.startsWith "vmovdqu " || s.startsWith "vmovdqa ") && (s.splitOn "zmm").length > 1
    then (s.take 7).toString ++ "64 " ++ (s.drop 8).toString else s
  return s

/-- Kraken's label names beginning with a dot, renamed: in NASM they would be local labels. -/
def undot (l : String) : String := if l.startsWith "." then "dot" ++ l else l

def renameDots (p : Program) : Program := p.map (mapDirective (ConstMap.rename undot))

/-- An operand of a kind of the allowed list at a position (0, 1, 2, 3) of an AT&T line. -/
def instanceOperand (kind : String) (pos : Nat) : Option String :=
  let pick (xs : List String) := xs[pos]?
  match kind with
  | "r64" => pick ["%rax", "%rbx", "%rdx", "%rsi"]
  | "r32" => pick ["%eax", "%ebx", "%edx", "%esi"]
  | "r16" => pick ["%ax", "%bx", "%dx", "%si"]
  | "r8" => pick ["%al", "%bl", "%dl", "%sil"]
  | "cl" => some "%cl"
  | "imm" => some "$1"
  | "imm64" => some "$0x123456789"
  | "xmm" => pick ["%xmm1", "%xmm2", "%xmm3", "%xmm4"]
  | "ymm" => pick ["%ymm1", "%ymm2", "%ymm3", "%ymm4"]
  | "zmm" => pick ["%zmm1", "%zmm2", "%zmm3", "%zmm4"]
  | "m8" | "m16" | "m32" | "m64" | "m128" | "m256" | "m512" => some "8(%rdi,%rsi,4)"
  | "label" => some "L"
  | _ => none

/-- An AT&T line of the form `mnemonic`, `operands` of a row of the allowed list, if it can be written. -/
def instanceOf (mn ops : String) : Option String := do
  if mn.startsWith "." || mn.startsWith "%" || mn.startsWith "mov %" then none
  if ops == "-" then return mn
  let kinds := ops.splitOn ","
  let mut out : Array String := #[]
  for i in [0:kinds.length] do
    out := out.push (← instanceOperand kinds[i]! i)
  if (mn == "sha256rnds2" || mn == "pblendvb") && out.size == 3 then out := out.set! 0 "%xmm0"
  return mn ++ " " ++ ", ".intercalate out.toList

/-- The rows of a TSV in the allowed list's format: mnemonic, operands, state. -/
def tsvRows (tsv : String) : List (String × String × String) :=
  (tsv.splitOn "\n").filterMap fun l =>
    match l.splitOn "\t" with
    | mn :: ops :: st :: _ => if mn == "mnemonic" then none else some (mn, ops, st)
    | _ => none

end GrakenTests.Nasm
