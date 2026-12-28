module

public import Graken.Nasm.Expr
public import Kraken.X64.PrintIntel

/-!
# NASM operands

Registers, memory operands and immediates as nasm writes them, and their Kraken values.

**Registers** (any case): `rax`..`r15`, `eax`..`r15d`, `ax`..`r15w`, `al`..`r15b` with `spl bpl sil dil`,
`ah bh ch dh`, and `xmm0`..`xmm31`, `ymm0`..`ymm31`, `zmm0`..`zmm31`. nasm has no `rip` register.

**Memory operands**: `[size] [rel|abs|nosplit ... base + index*scale + disp]`. The registers make the
address, as nasm reads the text:

* a register written without a scale is the base, the next one the index (`[rbx + rax]`: base `rbx`, index
  `rax`); a register written with a scale, even `*1`, is the index (`[rax*1 + rbx]`: base `rbx`); the scale
  may stand on either side (`[4*rbx]`);
* with no base, `[rax*2]` is the index `rax` scaled by 2 and no base, Kraken's `(,%rax,2)`. nasm assembles
  `[rax*2]` as `[rax+rax]` and `[rax*1]` as `[rax]` unless `nosplit` is written: the same address, but not
  the same instruction bytes; `nosplit` is accepted and changes nothing in the value;
* `rsp` cannot be an index (nasm swaps it with the base; the reader refuses), the scales are 1, 2, 4 and 8
  (nasm's `rax*3` is `rax+rax*2`: write that), 16-bit registers make no address in 64-bit mode, and 32-bit
  registers make a 32-bit address (`Instr.regular .W32 ...`, nasm's `67` prefix);
* without a register the address is RIP-relative under `rel` or `default rel`, `[rel L]` being Kraken's
  `L(%rip)` (`AddrExpr` with base `rip` and the displacement `L - after_current_instruction`), and absolute
  under `abs` or `default abs`, Kraken's bare `L`. With neither, nasm 3 reads it as absolute with a
  deprecation warning; the reader refuses it. `rel` on a number (nasm: absolute, with a warning) and
  `rel` beside a register (nasm: ignored, with a warning) are refused too.

A displacement that is a number must fit nasm's 32-bit field (`[-2^31, 2^31)` for a 64-bit address).
Segment overrides and displacement-size hints (`[byte rax+8]`) are not supported.
-/

@[expose] public section

namespace Graken.Nasm

open Kraken.X64

def lower (s : String) : String := s.map Char.toLower

/-- A general-purpose register by its name in nasm (lower case). -/
def gpReg? (s : String) : Option RegW :=
  let r64 : List (String × Reg64) := [("rax", .rax), ("rbx", .rbx), ("rcx", .rcx), ("rdx", .rdx),
    ("rsi", .rsi), ("rdi", .rdi), ("rsp", .rsp), ("rbp", .rbp), ("r8", .r8), ("r9", .r9), ("r10", .r10),
    ("r11", .r11), ("r12", .r12), ("r13", .r13), ("r14", .r14), ("r15", .r15)]
  let r32 : List (String × Reg64) := [("eax", .rax), ("ebx", .rbx), ("ecx", .rcx), ("edx", .rdx),
    ("esi", .rsi), ("edi", .rdi), ("esp", .rsp), ("ebp", .rbp), ("r8d", .r8), ("r9d", .r9), ("r10d", .r10),
    ("r11d", .r11), ("r12d", .r12), ("r13d", .r13), ("r14d", .r14), ("r15d", .r15)]
  let r16 : List (String × Reg64) := [("ax", .rax), ("bx", .rbx), ("cx", .rcx), ("dx", .rdx),
    ("si", .rsi), ("di", .rdi), ("sp", .rsp), ("bp", .rbp), ("r8w", .r8), ("r9w", .r9), ("r10w", .r10),
    ("r11w", .r11), ("r12w", .r12), ("r13w", .r13), ("r14w", .r14), ("r15w", .r15)]
  let r8 : List (String × Reg64) := [("al", .rax), ("bl", .rbx), ("cl", .rcx), ("dl", .rdx),
    ("sil", .rsi), ("dil", .rdi), ("spl", .rsp), ("bpl", .rbp), ("r8b", .r8), ("r9b", .r9), ("r10b", .r10),
    ("r11b", .r11), ("r12b", .r12), ("r13b", .r13), ("r14b", .r14), ("r15b", .r15)]
  match s with
  | "ah" => some ⟨.W8, .ah⟩ | "bh" => some ⟨.W8, .bh⟩ | "ch" => some ⟨.W8, .ch⟩ | "dh" => some ⟨.W8, .dh⟩
  | _ =>
    match r64.lookup s, r32.lookup s, r16.lookup s, r8.lookup s with
    | some r, _, _, _ => some ⟨.W64, .low r .W64⟩
    | _, some r, _, _ => some ⟨.W32, .low r .W32⟩
    | _, _, some r, _ => some ⟨.W16, .low r .W16⟩
    | _, _, _, some r => some ⟨.W8, .low r .W8⟩
    | _, _, _, _ => none

def regMm? (n : Nat) : Option RegMm :=
  [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14, .mm15,
   .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23, .mm24, .mm25, .mm26, .mm27, .mm28, .mm29, .mm30,
   .mm31][n]?

def regMmIndex : RegMm → Nat
  | .mm0 => 0 | .mm1 => 1 | .mm2 => 2 | .mm3 => 3 | .mm4 => 4 | .mm5 => 5 | .mm6 => 6 | .mm7 => 7
  | .mm8 => 8 | .mm9 => 9 | .mm10 => 10 | .mm11 => 11 | .mm12 => 12 | .mm13 => 13 | .mm14 => 14
  | .mm15 => 15 | .mm16 => 16 | .mm17 => 17 | .mm18 => 18 | .mm19 => 19 | .mm20 => 20 | .mm21 => 21
  | .mm22 => 22 | .mm23 => 23 | .mm24 => 24 | .mm25 => 25 | .mm26 => 26 | .mm27 => 27 | .mm28 => 28
  | .mm29 => 29 | .mm30 => 30 | .mm31 => 31

/-- A vector register by its name in nasm (lower case). -/
def avxReg? (s : String) : Option AvxRegW :=
  let num (p : String) : Option RegMm :=
    if s.startsWith p then
      let d := (s.drop p.length).toString
      match d.toNat? with
      | some n => if toString n == d then regMm? n else none
      | none => none
    else none
  match num "xmm", num "ymm", num "zmm" with
  | some m, _, _ => some ⟨.W128, .xmm m⟩
  | _, some m, _ => some ⟨.W256, .ymm m⟩
  | _, _, some m => some ⟨.W512, .zmm m⟩
  | _, _, _ => none

/-- A register operand. -/
inductive RegName where
  | gp (r : RegW)
  | avx (r : AvxRegW)

instance : Inhabited RegName := ⟨.gp ⟨.W64, .low .rax .W64⟩⟩

def regName? (s : String) : Option RegName :=
  let s := lower s
  match gpReg? s with
  | some r => some (.gp r)
  | none => (avxReg? s).map .avx

def isRegName (s : String) : Bool := (regName? s).isSome

/-- A size keyword. -/
inductive Size | byte | word | dword | qword | tword | oword | yword | zword
  deriving Repr, BEq, Inhabited, DecidableEq

def size? (s : String) : Option Size :=
  match lower s with
  | "byte" => some .byte | "word" => some .word | "dword" => some .dword | "qword" => some .qword
  | "tword" => some .tword | "oword" => some .oword | "yword" => some .yword | "zword" => some .zword
  | _ => none

def Size.name : Size → String
  | .byte => "byte" | .word => "word" | .dword => "dword" | .qword => "qword"
  | .tword => "tword" | .oword => "oword" | .yword => "yword" | .zword => "zword"

def Size.width? : Size → Option Width
  | .byte => some .W8 | .word => some .W16 | .dword => some .W32 | .qword => some .W64 | _ => none

def Size.avxWidth? : Size → Option AvxWidth
  | .oword => some .W128 | .yword => some .W256 | .zword => some .W512 | _ => none

/-- A memory operand as written. -/
structure Mem where
  size : Option Size
  /-- `rel` (true) or `abs` (false) written inside the brackets -/
  rel : Option Bool
  nosplit : Bool
  body : Expr
  deriving Inhabited

/-- An operand as written. -/
inductive Opd where
  | reg (r : RegName)
  | mem (m : Mem)
  /-- an expression: a number, a label (a jump target), ...; `strict`, a size keyword, `short`/`near` -/
  | imm (strict : Bool) (size : Option Size) (dist : Option String) (e : Expr)
  deriving Inhabited

def Opd.describe : Opd → String
  | .reg (.gp ⟨w, r⟩) => s!"the register {r.toStr} ({w.bits} bits)"
  | .reg (.avx ⟨_, r⟩) => s!"the register {toString r}"
  | .mem _ => "a memory operand"
  | .imm .. => "an immediate"

/-- What the reader knows while it reads: `default rel`/`default abs` (none: neither was written) and the
last label not starting with a dot, which owns the local labels. -/
structure State where
  defaultRel : Option Bool := none
  scope : Option String := none
  deriving Inhabited

/-- The operands of a line: its tokens cut at the commas outside brackets and parentheses. -/
def splitOperands (ts : List Tok) : List (List Tok) := Id.run do
  let mut out : Array (List Tok) := #[]
  let mut cur : Array Tok := #[]
  let mut depth : Nat := 0
  for t in ts do
    if t == .sym "," && depth == 0 then
      out := out.push cur.toList
      cur := #[]
    else
      if t == .sym "[" || t == .sym "(" then depth := depth + 1
      if (t == .sym "]" || t == .sym ")") && depth > 0 then depth := depth - 1
      cur := cur.push t
  out := out.push cur.toList
  return out.toList

/-- Read one operand from its tokens. -/
def parseOperand (ts : List Tok) : Except String Opd := do
  let (strict, ts) := match ts with
    | .ident s :: rest => if lower s == "strict" then (true, rest) else (false, ts)
    | _ => (false, ts)
  let (size, ts) := match ts with
    | .ident s :: rest => match size? s with
      | some z => (some z, rest)
      | none => (none, ts)
    | _ => (none, ts)
  let (dist, ts) := match ts with
    | .ident s :: rest => if lower s == "short" || lower s == "near" then (some (lower s), rest) else (none, ts)
    | _ => (none, ts)
  if ts.any (fun t => match t with | .ident p => lower p == "ptr" | _ => false) then
    throw "'ptr' is GNU's Intel syntax (QWORD PTR [x]): nasm writes qword [x]"
  if ts.any (fun t => match t with | .ident p => lower p == "offset" | _ => false) then
    throw "'offset' is GNU's Intel syntax (OFFSET L): nasm writes L"
  match ts with
  | [] => throw "an operand is missing"
  | .sym "[" :: rest =>
    unless rest.getLast? == some (.sym "]") do throw "a memory operand must end with ']'"
    if strict then throw "'strict' does not apply to a memory operand"
    if dist.isSome then throw s!"'{dist.getD ""}' does not apply to a memory operand"
    let mut inner := rest.dropLast
    let mut rel : Option Bool := none
    let mut nosplit := false
    repeat
      match inner with
      | .ident s :: more =>
        match lower s with
        | "rel" => if rel.isSome then throw "'rel'/'abs' written twice" else rel := some true; inner := more
        | "abs" => if rel.isSome then throw "'rel'/'abs' written twice" else rel := some false; inner := more
        | "nosplit" => nosplit := true; inner := more
        | k =>
          if (size? k).isSome then throw s!"displacement size hints ('[{k} ...]') are not supported"
          break
      | _ => break
    match inner with
    | .ident s :: .sym ":" :: _ => throw s!"segment overrides ('{s}:') are not supported: Kraken has no segments"
    | _ => pure ()
    if inner.isEmpty then throw "an empty memory operand"
    return .mem { size, rel, nosplit, body := ← parseExpr inner }
  | [.ident s] =>
    match regName? s with
    | some r =>
      if strict || size.isSome || dist.isSome then throw s!"no keyword may stand before the register {s}"
      return .reg r
    | none => return .imm strict size dist (.name s)
  | _ =>
    if ts.contains (.sym "[") then throw "unexpected '[' in an operand"
    return .imm strict size dist (← parseExpr ts)

/-! ## Effective addresses -/

/-- The terms of a sum, with their signs (true: added). -/
partial def addTerms (e : Expr) : List (Bool × Expr) :=
  match e with
  | .bin "+" a b => addTerms a ++ addTerms b
  | .bin "-" a b => addTerms a ++ (addTerms b).map (fun (s, t) => (!s, t))
  | .neg a => (addTerms a).map (fun (s, t) => (!s, t))
  | .plus a => addTerms a
  | t => [(true, t)]

/-- A register in an address: the register, its scale, whether a scale was written. -/
structure AddrReg where
  w : Width
  r : Reg64
  scale : Nat
  scaled : Bool

def addrGp (name : String) : Except String (Option (Width × Reg64)) := do
  match regName? name with
  | none =>
    if lower name == "rip" then throw "nasm has no rip register: write [rel label]"
    return none
  | some (.avx _) => throw s!"the vector register {name} cannot make an address (no VSIB in Kraken)"
  | some (.gp ⟨w, r⟩) =>
    match w, r with
    | .W64, .low r _ => return some (.W64, r)
    | .W32, .low r _ => return some (.W32, r)
    | .W16, _ => throw s!"16-bit registers ({name}) make no address in 64-bit mode"
    | _, _ => throw s!"the 8-bit register {name} cannot make an address"

/-- A term of an address that holds a register: `r`, `r*k`, `k*r` (`k` a number). -/
partial def regTerm (e : Expr) : Except String (Option AddrReg) := do
  match e with
  | .name s =>
    match ← addrGp s with
    | some (w, r) => return some { w, r, scale := 1, scaled := false }
    | none => return none
  | .bin "*" a b =>
    let ra ← regTerm a
    let rb ← regTerm b
    match ra, rb with
    | some _, some _ => throw "two registers multiplied in an address"
    | some x, none =>
      if b.names.any isRegName then throw "invalid effective address"
      if !b.names.isEmpty then return none
      return some { x with scale := x.scale * (← b.eval), scaled := true }
    | none, some y =>
      if a.names.any isRegName then throw "invalid effective address"
      if !a.names.isEmpty then return none
      return some { y with scale := y.scale * (← a.eval), scaled := true }
    | none, none =>
      if e.names.any isRegName then throw "invalid effective address (a register in a product)"
      return none
  | _ =>
    if e.names.any isRegName then throw "invalid effective address (a register in an expression)"
    return none

def scaleWidth? : Nat → Option Width
  | 1 => some .W8 | 2 => some .W16 | 4 => some .W32 | 8 => some .W64 | _ => none

def isSmallDisp (aw : Width) (d : Int64) : Bool :=
  let v := d.toInt
  if aw == .W32 then -(2 ^ 31 : Int) ≤ v && v < 2 ^ 32 else -(2 ^ 31 : Int) ≤ v && v < 2 ^ 31

/-- The displacement of the constant terms of an address, kept as written (see `Expr.toConst`). -/
def dispOf (scope : Option String) (terms : List (Bool × Expr)) : Except String ConstExpr := do
  let isReg := isRegName
  -- all numbers: their sum
  if terms.all (fun (_, t) => t.names.isEmpty) then
    let mut v : Nat := 0
    for (s, t) in terms do
      if t.hasPos then throw "'$' and '$$' (positions) have no Kraken meaning"
      let x ← t.eval
      v := if s then (v + x) % m64 else (v + m64 - x) % m64
    return .int64 (Int64.ofNat v)
  match terms with
  | [] => return .int64 0
  | (s, t) :: rest =>
    let first ← t.toConst isReg scope
    let first ← if s then pure first else
      if t.names.isEmpty then pure (.int64 (Int64.ofNat ((m64 - (← t.eval)) % m64)))
      else throw "a negated label has no Kraken meaning"
    rest.foldlM (init := first) fun acc (s, t) => do
      let c ← t.toConst isReg scope
      return if s then .add acc c else .sub acc c

/-- The Kraken address of a memory operand and its address width. -/
def Mem.resolve (st : State) (m : Mem) : Except String (AddrExpr × Width) := do
  let terms := addTerms m.body
  let mut regs : Array AddrReg := #[]
  let mut consts : Array (Bool × Expr) := #[]
  for (s, t) in terms do
    match ← regTerm t with
    | some r =>
      unless s do throw "a register cannot be subtracted in an address"
      regs := regs.push r
    | none => consts := consts.push (s, t)
  let disp ← dispOf st.scope consts.toList
  if regs.isEmpty then
    let rel := m.rel <|> st.defaultRel
    match rel with
    | some true =>
      if (consts.toList.all fun (_, t) => t.names.isEmpty) then
        if m.rel.isSome then
          throw "'rel' on a number: nasm reads it as an absolute address (with a warning); write [abs ...]"
        throw "a number under 'default rel': nasm reads it as an absolute address (with a warning); write [abs ...]"
      return ({ base := some .rip, idx := none, disp := .sub disp .after_current_instruction }, .W64)
    | some false =>
      if let .int64 d := disp then
        unless isSmallDisp .W64 d do throw s!"the absolute address {d} does not fit nasm's 32-bit field"
      return ({ base := none, idx := none, disp }, .W64)
    | none =>
      throw "nasm reads [x] with no register as absolute, with a deprecation warning (implicit default abs): write [abs x], [rel x], or 'default rel'/'default abs'"
  if m.rel == some true then
    throw "'rel' beside a register: nasm ignores it (with a warning); remove it"
  let aw := match regs.toList with
    | r :: _ => r.w
    | [] => .W64
  unless regs.all (·.w == aw) do throw "the registers of an address must all be 64-bit or all 32-bit"
  let (base, idx) ← match regs.toList with
    | [a] =>
      if a.scaled then pure (none, some a) else pure (some a, none)
    | [a, b] =>
      match a.scaled, b.scaled with
      | false, false => pure (some a, some b)
      | false, true => pure (some a, some b)
      | true, false => pure (some b, some a)
      | true, true => throw "two scaled registers in an address"
    | _ => throw "more than two registers in an address"
  let idx ← idx.mapM fun (i : AddrReg) => do
    if i.r == .rsp then
      throw "rsp cannot be an index register (nasm swaps it with the base): write [rsp + ...] with rsp unscaled first"
    match scaleWidth? i.scale with
    | some s => pure ({ reg := i.r, scale := s } : AddrIndex)
    | none =>
      if i.scale == 3 || i.scale == 5 || i.scale == 9 then
        throw s!"the scale {i.scale}: nasm writes r*{i.scale} as r + r*{i.scale - 1}, and Kraken's scales are 1, 2, 4, 8: write that"
      throw s!"invalid scale {i.scale} (1, 2, 4 or 8)"
  if let .int64 d := disp then
    unless isSmallDisp aw d do throw s!"the displacement {d} does not fit nasm's 32-bit field"
  return ({ base := base.map (fun b => .reg b.r), idx, disp }, aw)

end Graken.Nasm
