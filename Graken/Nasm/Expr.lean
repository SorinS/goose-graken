module

public import Graken.Nasm.Lex

/-!
# NASM expressions

An operand's expression as nasm parses it (from the lowest precedence: `|`, `^`, `&`, `<< >>`, `+ -`,
`* / //`, then the unary `- + ~`), and its value:

* without a label it is a number, computed as nasm computes it, in 64 bits that wrap: `/` and `>>` are
  unsigned, `//` is signed, a shift count is taken modulo 64. The value is Kraken's `ConstExpr.int64`, the
  64-bit pattern read as a signed number, as Kraken's parser stores `$0xffffffffffffffff` (as `-1`);
* with labels it must be what Kraken's `ConstExpr` can hold, sums and differences: `L`, `L + 8`, `L - 8`,
  `b - a`, and nestings of these, kept as written (`L + 4` is `.add (.label "L") (.int64 4)`, as Kraken's
  parser reads `L+4`). A product, a shift or a negation of a label has no Kraken meaning and is refused.

`$` and `$$` (the current position and the section's start) are refused: Kraken's constants have no
such value (`ConstExpr.after_current_instruction` is the address after the instruction, not before it).
A local label `.x` is the label `f.x` of the last label `f` above it that does not start with a dot, as
in nasm.
-/

@[expose] public section

namespace Graken.Nasm

/-- An expression as parsed. Numbers are 64-bit patterns (`0 ≤ v < 2 ^ 64`). -/
inductive Expr where
  | num (v : Nat)
  /-- a name: a register (in an effective address) or a label -/
  | name (s : String)
  /-- `$` or `$$` -/
  | pos (s : String)
  | neg (e : Expr)
  | plus (e : Expr)
  | compl (e : Expr)
  | bin (op : String) (a b : Expr)
  deriving Repr, BEq, Inhabited

/-- The binary operators by precedence, lowest first. -/
def precLevels : List (List String) := [["|"], ["^"], ["&"], ["<<", ">>"], ["+", "-"], ["*", "/", "//"]]

mutual
/-- An expression at the precedence level `lvl` (an index into `precLevels`), and the tokens after it. -/
partial def parseLevel (lvl : Nat) (ts : List Tok) : Except String (Expr × List Tok) := do
  match precLevels[lvl]? with
  | none => parseUnary ts
  | some ops =>
    let (a, rest) ← parseLevel (lvl + 1) ts
    parseLoop lvl ops a rest

/-- The rest of a left-associative chain of the operators `ops` of the level `lvl`, after `a`. -/
partial def parseLoop (lvl : Nat) (ops : List String) (a : Expr) (ts : List Tok) :
    Except String (Expr × List Tok) := do
  match ts with
  | .sym o :: rest =>
    if ops.contains o then
      let (b, rest') ← parseLevel (lvl + 1) rest
      parseLoop lvl ops (.bin o a b) rest'
    else return (a, ts)
  | _ => return (a, ts)

partial def parseUnary (ts : List Tok) : Except String (Expr × List Tok) := do
  match ts with
  | .sym "-" :: rest => let (e, r) ← parseUnary rest; return (.neg e, r)
  | .sym "+" :: rest => let (e, r) ← parseUnary rest; return (.plus e, r)
  | .sym "~" :: rest => let (e, r) ← parseUnary rest; return (.compl e, r)
  | .num v :: rest => return (.num v, rest)
  | .str s :: rest => return (.num (← charValue s), rest)
  | .ident s :: rest => return (.name s, rest)
  | .sym "$" :: rest => return (.pos "$", rest)
  | .sym "$$" :: rest => return (.pos "$$", rest)
  | .sym "(" :: rest =>
    let (e, r) ← parseLevel 0 rest
    match r with
    | .sym ")" :: r' => return (e, r')
    | _ => throw "a '(' is not closed"
  | t :: _ => throw s!"unexpected '{t.show}' in an expression"
  | [] => throw "an expression is missing"
end

/-- The expression of exactly the tokens `ts`. -/
def parseExpr (ts : List Tok) : Except String Expr := do
  let (e, rest) ← parseLevel 0 ts
  match rest with
  | [] => return e
  | t :: _ => throw s!"unexpected '{t.show}' after an expression"

def Expr.names : Expr → List String
  | .name s => [s]
  | .neg e | .plus e | .compl e => e.names
  | .bin _ a b => a.names ++ b.names
  | _ => []

def Expr.hasPos : Expr → Bool
  | .pos _ => true
  | .neg e | .plus e | .compl e => e.hasPos
  | .bin _ a b => a.hasPos || b.hasPos
  | _ => false

def m64 : Nat := 2 ^ 64

/-- The 64-bit pattern `v` read as a signed number. -/
def toSigned (v : Nat) : Int := if v < 2 ^ 63 then v else (v : Int) - m64

/-- The value of an expression without names, as nasm computes it (64 bits, wrapping). -/
def Expr.eval : Expr → Except String Nat
  | .num v => pure v
  | .name s => throw s!"'{s}' is not a number"
  | .pos s => throw s!"'{s}' (a position) has no Kraken meaning"
  | .neg e => do return (m64 - (← e.eval)) % m64
  | .plus e => e.eval
  | .compl e => do return m64 - 1 - (← e.eval)
  | .bin op a b => do
    let x ← a.eval
    let y ← b.eval
    match op with
    | "+" => return (x + y) % m64
    | "-" => return (x + m64 - y) % m64
    | "*" => return (x * y) % m64
    | "/" => if y == 0 then throw "division by zero" else return x / y
    | "//" =>
      if y == 0 then throw "division by zero"
      else return ((toSigned x).tdiv (toSigned y) % (m64 : Int)).toNat
    | "<<" => return (x * 2 ^ (y % 64)) % m64
    | ">>" => return x / 2 ^ (y % 64)
    | "&" => return x &&& y
    | "|" => return x ||| y
    | "^" => return x ^^^ y
    | _ => throw s!"operator '{op}' is not supported"

/-- What a name is in nasm when it is a register Kraken's syntax does not have: such a name is never a
label (nasm reads `mov ax, ds` as a segment register, `mov rax, r16` as an APX register). -/
def foreignReg? (name : String) : Option String :=
  let s := name.map Char.toLower
  let numbered (p : String) (lo hi : Nat) : Bool :=
    s.startsWith p && (s.length > p.length) &&
      match (s.drop p.length).toString.toNat? with
      | some k => lo ≤ k && k < hi && toString k == (s.drop p.length).toString
      | none => false
  let apx : Bool :=
    let t := if s.endsWith "d" || s.endsWith "w" || s.endsWith "b" then (s.dropEnd 1).toString else s
    t.startsWith "r" && t.length > 1 &&
      match (t.drop 1).toString.toNat? with
      | some k => 16 ≤ k && k < 32 && toString k == (t.drop 1).toString
      | none => false
  if ["es", "cs", "ss", "ds", "fs", "gs"].contains s then some "a segment register"
  else if ["rip", "eip", "ip"].contains s then some "the instruction pointer (write [rel label])"
  else if numbered "cr" 0 16 || numbered "dr" 0 16 || numbered "tr" 0 8 then some "a control, debug or test register"
  else if s == "st" || numbered "st" 0 8 then some "an x87 register"
  else if numbered "mm" 0 8 then some "an MMX register"
  else if numbered "k" 0 8 then some "an AVX-512 mask register"
  else if numbered "bnd" 0 4 then some "a bound register"
  else if numbered "tmm" 0 8 then some "a tile register"
  else if apx then some "an APX register"
  else none

/-- nasm's keywords, which are no label. -/
def nasmKeywords : List String :=
  ["byte", "word", "dword", "qword", "tword", "oword", "yword", "zword", "far", "near", "short", "strict",
   "nosplit", "rel", "abs", "seg", "wrt", "to", "ptr", "offset"]

/-- The label a name stands for: a local label `.x` belongs to `scope`, the last non-local label. -/
def resolveLabel (scope : Option String) (s : String) : Except String String := do
  if let some what := foreignReg? s then throw s!"'{s}' is {what} in nasm, which Kraken's syntax does not have"
  if nasmKeywords.contains (s.map Char.toLower) then throw s!"'{s}' is a nasm keyword, not a label"
  let s := if s.startsWith "$" then (s.drop 1).toString else s
  if s.startsWith ".." then throw s!"'{s}': nasm's special labels (..@, ..start) are not supported"
  if s.startsWith "." then
    match scope with
    | some f => return f ++ s
    | none => return s
  return s

/-- The Kraken constant of an expression (see the module's doc): a number, or sums and differences of
labels and numbers, kept as written. `isReg` says which names are registers (refused here). -/
partial def Expr.toConst (isReg : String → Bool) (scope : Option String) (e : Expr) :
    Except String Kraken.X64.ConstExpr := do
  if e.hasPos then throw "'$' and '$$' (positions) have no Kraken meaning"
  if let some r := e.names.find? isReg then throw s!"the register {r} cannot stand in a constant"
  if e.names.isEmpty then return .int64 (Int64.ofNat (← e.eval))
  match e with
  | .name s => return .label (← resolveLabel scope s)
  | .plus a => a.toConst isReg scope
  | .bin "+" a b => return .add (← a.toConst isReg scope) (← b.toConst isReg scope)
  | .bin "-" a b => return .sub (← a.toConst isReg scope) (← b.toConst isReg scope)
  | _ => throw "with a label, Kraken's constants are sums and differences of labels and numbers"

end Graken.Nasm
