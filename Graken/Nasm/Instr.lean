module

public import Graken.Nasm.Operand

/-!
# NASM instructions

One instruction of NASM text to Kraken's `Instr`, the value Kraken's AT&T parser gives for the same
instruction written in AT&T syntax. The operands come destination first, as Kraken's constructors take
them; the operation width comes from the general-purpose registers, else from a size keyword on a memory
operand (`byte`, `word`, `dword`, `qword`; `oword`, `yword`, `zword` for vectors). Where neither fixes
it the reader refuses, even where nasm 3.02 does not (it takes the first form of its table: `inc [rax]`
is `inc byte [rax]`, `push [rax]` is `push qword [rax]`).

What the reader refuses besides nasm's own errors, and why, is said where it does so; the forms whose
encoding nasm chooses differently from the text (`[rax*2]`, `mov rax, 1` under `-Ox`, ...) are listed in
Graken's README.
-/

@[expose] public section

namespace Graken.Nasm

open Kraken.X64

/-- An operand with its memory address resolved. -/
inductive ROpd where
  | gp (rw : RegW)
  | avx (rw : AvxRegW)
  | mem (size : Option Size) (a : AddrExpr) (aw : Width)
  | imm (strict : Bool) (size : Option Size) (dist : Option String) (e : Expr)

instance : Inhabited ROpd := ⟨.imm false none none (.num 0)⟩

def ROpd.describe : ROpd → String
  | .gp ⟨w, r⟩ => s!"the {w.bits}-bit register {r.toStr}"
  | .avx ⟨_, r⟩ => s!"the register {toString r}"
  | .mem .. => "a memory operand"
  | .imm .. => "an immediate"

def ROpd.isMem : ROpd → Bool | .mem .. => true | _ => false
def ROpd.isImm : ROpd → Bool | .imm .. => true | _ => false

def resolveOpd (st : State) : Opd → Except String ROpd
  | .reg (.gp r) => pure (.gp r)
  | .reg (.avx r) => pure (.avx r)
  | .mem m => do let (a, aw) ← m.resolve st; return .mem m.size a aw
  | .imm s z d e => pure (.imm s z d e)

/-- What the instruction is read in: the reader's state and the prefixes written before it. -/
structure Ctx where
  st : State
  pfx : List String

/-- The address width of the instruction: that of its memory operand, else 64 bits. -/
def addrWidth (ops : List ROpd) : Except String Width := do
  match ops.filter ROpd.isMem with
  | [] => return .W64
  | [.mem _ _ aw] => return aw
  | _ => throw "two memory operands"

/-! ## Widths -/

def ROpd.gpWidth? : ROpd → Except String (Option Width)
  | .gp ⟨w, _⟩ => pure (some w)
  | .mem (some z) .. => match z.width? with
    | some w => pure (some w)
    | none => throw s!"'{z.name}' is not the size of a general-purpose operand"
  | .mem none .. => pure none
  | .imm _ (some _) _ _ => pure none
  | .imm .. => pure none
  | .avx ⟨_, r⟩ => throw s!"the vector register {toString r} where a general-purpose operand is expected"

/-- The width the operands agree on (registers and size keywords), or none. -/
def gpWidthOf (ops : List ROpd) : Except String (Option Width) := do
  let mut w : Option Width := none
  for o in ops do
    if let some x ← o.gpWidth? then
      match w with
      | some y => if x != y then throw s!"the operand sizes do not match ({y.bits} and {x.bits} bits)"
      | none => w := some x
  return w

def noSize (mn : String) : Except String Width :=
  throw s!"the operation size of '{mn}' is not specified: write byte, word, dword or qword on the memory operand"

/-- The operation width of `mn` from `ops`, which must determine it. -/
def needWidth (mn : String) (ops : List ROpd) : Except String Width := do
  match ← gpWidthOf ops with
  | some w => return w
  | none => noSize mn

def checkWidths (mn : String) (w : Width) (ok : List Width) : Except String Unit := do
  unless ok.contains w do
    throw s!"'{mn}' has no {w.bits}-bit form (it takes {", ".intercalate (ok.map fun w => s!"{w.bits}")} bits)"

/-! ## Operands at a width -/

def toReg (w : Width) : ROpd → Except String (Reg w)
  | .gp ⟨w', r⟩ => if h : w' = w then pure (h ▸ r) else throw s!"the operand sizes do not match ({w'.bits} and {w.bits} bits)"
  | o => throw s!"expected a {w.bits}-bit register, not {o.describe}"

def toRM (w : Width) : ROpd → Except String (RegOrMem w)
  | .gp ⟨w', r⟩ => if h : w' = w then pure (.reg (h ▸ r)) else throw s!"the operand sizes do not match ({w'.bits} and {w.bits} bits)"
  | .mem _ a _ => pure (.mem a)
  | o => throw s!"expected a register or memory operand, not {o.describe}"

/-- The ranges of the immediates of nasm's encodings. -/
inductive ImmKind where
  /-- of an operation of this width: 8, 16, 32 bits as written, 64 bits a sign-extended 32-bit field -/
  | op (w : Width)
  /-- `mov r64, imm`: any 64-bit number -/
  | mov64
  /-- a shift or rotate count: an unsigned byte -/
  | count
  /-- another 8-bit immediate (`pshufd`, `vpternlogd`, ...) -/
  | imm8

def checkRange (k : ImmKind) (c : ConstExpr) : Except String Unit := do
  let .int64 i := c | return ()
  let v := i.toInt
  let (lo, hi, what) : Int × Int × String := match k with
    | .op .W8 => (-128, 256, "8 bits")
    | .op .W16 => (-(2 ^ 15), 2 ^ 16, "16 bits")
    | .op .W32 => (-(2 ^ 31), 2 ^ 32, "32 bits")
    | .op .W64 => (-(2 ^ 31), 2 ^ 31, "the sign-extended 32 bits of a 64-bit operation")
    | .mov64 => (-(2 ^ 63), 2 ^ 63, "64 bits")
    | .count => (0, 256, "an unsigned byte")
    | .imm8 => (-128, 256, "8 bits")
  unless lo ≤ v && v < hi do throw s!"the immediate {v} does not fit {what}"

/-- The constant of an immediate operand, checked against the range of its field. -/
def immConst (ctx : Ctx) (k : ImmKind) : ROpd → Except String ConstExpr
  | .imm _ size dist e => do
    if let some d := dist then throw s!"'{d}' applies only to a jump target"
    if let some z := size then throw s!"a size keyword ('{z.name}') on this immediate is not supported"
    let c ← e.toConst isRegName ctx.st.scope
    checkRange k c
    return c
  | o => throw s!"expected an immediate, not {o.describe}"

def toOperand (ctx : Ctx) (w : Width) (o : ROpd) (k : ImmKind := .op w) : Except String (Operand w) :=
  match o with
  | .imm .. => (Operand.imm ·) <$> immConst ctx k o
  | o => (Operand.regOrMem ·) <$> toRM w o

def regular (ops : List ROpd) (w : Width) (op : Operation w) : Except String Instr := do
  return .regular (← addrWidth ops) w op

/-- The high-byte registers cannot stand where a REX prefix is needed (nasm: "cannot use high byte
register in this instruction"): beside r8..r15, spl, bpl, sil, dil, or in a 64-bit operation. -/
def checkHighByte (w : Width) (ops : List ROpd) : Except String Unit := do
  let isHigh : ROpd → Bool
    | .gp ⟨_, .ah⟩ | .gp ⟨_, .bh⟩ | .gp ⟨_, .ch⟩ | .gp ⟨_, .dh⟩ => true
    | _ => false
  let extReg (r : Reg64) : Bool := [Reg64.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15].contains r
  let needsRex : ROpd → Bool
    | .gp ⟨_, .low r .W8⟩ => extReg r || [Reg64.rsp, .rbp, .rsi, .rdi].contains r
    | .gp ⟨_, .low r _⟩ => extReg r
    | .mem _ a _ =>
      (match a.base with | some (.reg r) => extReg r | _ => false) ||
      (match a.idx with | some i => extReg i.reg | none => false)
    | _ => false
  if ops.any isHigh && (w == .W64 || ops.any needsRex) then
    throw "a high-byte register (ah, bh, ch, dh) cannot stand where a REX prefix is needed (r8..r15, spl, bpl, sil, dil, a 64-bit operation)"

/-! ## Condition codes, targets -/

def condCode? : String → Option CondCode
  | "o" => some .o | "no" => some .no
  | "b" | "c" | "nae" => some .b
  | "ae" | "nc" | "nb" => some .ae
  | "e" | "z" => some .z
  | "ne" | "nz" => some .nz
  | "be" | "na" => some .be
  | "a" | "nbe" => some .a
  | "s" => some .s | "ns" => some .ns
  | "p" | "pe" => some .p
  | "np" | "po" => some .np
  | "l" | "nge" => some .l
  | "ge" | "nl" => some .ge
  | "le" | "ng" => some .le
  | "g" | "nle" => some .g
  | _ => none

/-- A jump target: a label, alone (Kraken's targets are labels; `jmp L+8` and `jmp 0x1000` have no
meaning in its syntax). -/
def targetLabel (ctx : Ctx) (mn : String) (allowShort : Bool) : ROpd → Except String String
  | .imm strict size dist e => do
    if strict then throw "'strict' on a jump target is not supported"
    if let some z := size then throw s!"'{z.name}' on a jump target is not supported"
    if dist == some "short" && !allowShort then throw s!"'short' does not apply to '{mn}'"
    match e with
    | .name s =>
      if isRegName s then throw s!"'{mn}' takes a label here"
      resolveLabel ctx.st.scope s
    | _ => throw s!"the target of '{mn}' must be a label (Kraken's targets are labels, not addresses)"
  | o => throw s!"the target of '{mn}' must be a label, not {o.describe}"

def relTarget (l : String) : RelRegOrMem := .rel (.sub (.label l) .after_current_instruction)

/-! ## Vector operands -/

def ROpd.avxWidth? : ROpd → Except String (Option AvxWidth)
  | .avx ⟨w, _⟩ => pure (some w)
  | .mem (some z) .. => match z.avxWidth? with
    | some w => pure (some w)
    | none => throw s!"'{z.name}' is not the size of a vector operand (oword, yword, zword)"
  | .mem none .. => pure none
  | .imm .. => pure none
  | .gp ⟨_, r⟩ => throw s!"the general-purpose register {r.toStr} where a vector operand is expected"

def avxWidthOf (mn : String) (ops : List ROpd) : Except String AvxWidth := do
  let mut w : Option AvxWidth := none
  for o in ops do
    if let some x ← o.avxWidth? then
      match w with
      | some y => if x != y then throw s!"the vector operand sizes do not match ({y.bits} and {x.bits} bits)"
      | none => w := some x
  match w with
  | some x => return x
  | none => throw s!"the operand size of '{mn}' is not specified"

def toAReg (w : AvxWidth) : ROpd → Except String (AvxReg w)
  | .avx ⟨w', r⟩ => if h : w' = w then pure (h ▸ r) else throw s!"the vector operand sizes do not match ({w'.bits} and {w.bits} bits)"
  | o => throw s!"expected a {w.bits}-bit vector register, not {o.describe}"

def toARM (w : AvxWidth) : ROpd → Except String (AvxRegOrMem w)
  | .avx ⟨w', r⟩ => if h : w' = w then pure (.avx (h ▸ r)) else throw s!"the vector operand sizes do not match ({w'.bits} and {w.bits} bits)"
  | .mem _ a _ => pure (.mem a)
  | o => throw s!"expected a vector register or memory operand, not {o.describe}"

/-- Which registers an instruction's encodings reach: legacy SSE (`xmm0`..`xmm15`), VEX
(`xmm`/`ymm` 0..15), VEX or EVEX (all 32 registers, `zmm` too), EVEX only. -/
inductive Enc | sse | vex | vexEvex | evex

def checkEnc (mn : String) (e : Enc) (ops : List ROpd) : Except String Unit := do
  for o in ops do
    if let .avx ⟨w, r⟩ := o then
      let idx := match r with | .xmm m => regMmIndex m | .ymm m => regMmIndex m | .zmm m => regMmIndex m
      match e with
      | .sse =>
        unless w == .W128 && idx < 16 do throw s!"'{mn}' takes xmm0..xmm15, not {toString r}"
      | .vex =>
        unless w != .W512 && idx < 16 do throw s!"'{mn}' (VEX only) takes xmm0..xmm15 and ymm0..ymm15, not {toString r}"
      | _ => pure ()

def avx (ops : List ROpd) (w : AvxWidth) (op : AvxOperation w) : Except String Instr := do
  return .avx (← addrWidth ops) w op

/-- The bits a size keyword names. -/
def Size.bits : Size → Nat
  | .byte => 8 | .word => 16 | .dword => 32 | .qword => 64 | .tword => 80 | .oword => 128 | .yword => 256
  | .zword => 512

/-- A memory operand's size keyword, if written, must name `bits`. -/
def checkMemBits (mn : String) (o : ROpd) (bits : Nat) : Except String Unit := do
  if let .mem (some z) .. := o then
    unless z.bits == bits do throw s!"'{mn}' reads or writes {bits} bits of memory, not '{z.name}'"

/-- The general-purpose operand of a lane move of `n` bits (`pextr*`, `pinsr*`): a register of 32 bits (64
for `q`) or memory of `n` bits. -/
def laneGp (mn : String) (n : Width) (o : ROpd) : Except String ((w' : Width) × RegOrMem w') := do
  match o with
  | .gp ⟨w, r⟩ =>
    let want : Width := if n == .W64 then .W64 else .W32
    if h : w = want then return ⟨want, .reg (h ▸ r)⟩
    else throw s!"the general-purpose register of '{mn}' is a {want.bits}-bit register"
  | .mem _ a _ => checkMemBits mn o n.bits; return ⟨n, .mem a⟩
  | o => throw s!"'{mn}' takes a general-purpose register or memory here, not {o.describe}"

/-- The lane width of a suffix (`b w d q`, or the unpack suffixes `bw wd dq qdq`). -/
def laneOf? : String → Option Width
  | "b" | "bw" => some .W8 | "w" | "wd" => some .W16 | "d" | "dq" => some .W32 | "q" | "qdq" => some .W64
  | _ => none

/-! ## The instruction table -/

def arity (mn : String) (ops : List ROpd) (n : Nat) : Except String Unit := do
  unless ops.length == n do
    throw s!"'{mn}' takes {n} operand{if n == 1 then "" else "s"}, not {ops.length}"

/-- Two general-purpose operands `d, s` of an ALU operation: their width, `d` as a destination and `s` as a
source (register, memory or immediate). -/
def aluOps (ctx : Ctx) (mn : String) (ops : List ROpd) (movLike : Bool := false) :
    Except String ((w : Width) × RegOrMem w × Operand w) := do
  arity mn ops 2
  let d := ops[0]!
  let s := ops[1]!
  if d.isMem && s.isMem then throw s!"'{mn}' takes no two memory operands"
  let w ← needWidth mn ops
  let k : ImmKind := match d, w with
    | .gp _, .W64 => if movLike then .mov64 else .op .W64
    | _, w => .op w
  let s ← match s with
    | .imm strict (some z) none e =>
      -- `mov r64, strict qword imm` / `strict dword imm`, nasm's ways to pick the encoding
      if movLike && w == .W64 && !d.isMem && (z == .qword || z == .dword) then do
        let c ← e.toConst isRegName ctx.st.scope
        checkRange (if z == .qword then .mov64 else .op .W64) c
        let _ := strict
        pure (Operand.imm c)
      else throw s!"a size keyword ('{z.name}') on this immediate is not supported"
    | s => toOperand ctx w s k
  checkHighByte w ops
  return ⟨w, ← toRM w d, s⟩

def unaryOp (mn : String) (ops : List ROpd) : Except String ((w : Width) × RegOrMem w) := do
  arity mn ops 1
  let w ← needWidth mn ops
  checkHighByte w ops
  return ⟨w, ← toRM w ops[0]!⟩

/-- `d, s` where `d` is a register and `s` a register or memory operand of its width, of the widths `ok`. -/
def regRM (mn : String) (ops : List ROpd) (ok : List Width) :
    Except String ((w : Width) × Reg w × RegOrMem w) := do
  arity mn ops 2
  let w ← needWidth mn ops
  checkWidths mn w ok
  checkHighByte w ops
  return ⟨w, ← toReg w ops[0]!, ← toRM w ops[1]!⟩

def shiftCount (ctx : Ctx) (o : ROpd) : Except String ShiftCountExpr := do
  match o with
  | .gp ⟨.W8, .low .rcx .W8⟩ => return .cl
  | .gp _ => throw "a shift count is cl or an immediate"
  | .imm .. => return .imm8 (← immConst ctx .count o)
  | o => throw s!"a shift count is cl or an immediate, not {o.describe}"

def aluCtor (mn : String) : Option ((w : Width) → RegOrMem w → Operand w → Operation w) :=
  match mn with
  | "add" => some fun _ d s => .add d s
  | "adc" => some fun _ d s => .adc d s
  | "sub" => some fun _ d s => .sub d s
  | "sbb" => some fun _ d s => .sbb d s
  | "and" => some fun _ d s => .and d s
  | "or" => some fun _ d s => .or d s
  | "xor" => some fun _ d s => .xor d s
  | "cmp" => some fun _ d s => .cmp d s
  | "test" => some fun _ d s => .test d s
  | "mov" => some fun _ d s => .mov d s
  | _ => none

def unaryCtor (mn : String) : Option ((w : Width) → RegOrMem w → Operation w) :=
  match mn with
  | "inc" => some fun _ d => .inc d
  | "dec" => some fun _ d => .dec d
  | "neg" => some fun _ d => .neg d
  | "not" => some fun _ d => .not d
  | "mul" => some fun _ d => .mul d
  | "div" => some fun _ d => .div d
  | "idiv" => some fun _ d => .idiv d
  | _ => none

def shiftCtor (mn : String) : Option ((w : Width) → RegOrMem w → ShiftCountExpr → Operation w) :=
  match mn with
  | "shl" | "sal" => some fun _ d c => .shl d c
  | "shr" => some fun _ d c => .shr d c
  | "sar" => some fun _ d c => .sar d c
  | "rol" => some fun _ d c => .rol d c
  | "ror" => some fun _ d c => .ror d c
  | "rcl" => some fun _ d c => .rcl d c
  | "rcr" => some fun _ d c => .rcr d c
  | _ => none

def btCtor (mn : String) : Option ((w : Width) → RegOrMem w → Operand w → Operation w) :=
  match mn with
  | "bt" => some fun _ d s => .bt d s
  | "bts" => some fun _ d s => .bts d s
  | "btr" => some fun _ d s => .btr d s
  | "btc" => some fun _ d s => .btc d s
  | _ => none

def regRMCtor (mn : String) : Option (List Width × ((w : Width) → Reg w → RegOrMem w → Operation w)) :=
  match mn with
  | "adcx" => some ([.W32, .W64], fun _ d s => .adcx d s)
  | "adox" => some ([.W32, .W64], fun _ d s => .adox d s)
  | "tzcnt" => some ([.W16, .W32, .W64], fun _ d s => .tzcnt d s)
  | "lzcnt" => some ([.W16, .W32, .W64], fun _ d s => .lzcnt d s)
  | "bsf" => some ([.W16, .W32, .W64], fun _ d s => .bsf d s)
  | "bsr" => some ([.W16, .W32, .W64], fun _ d s => .bsr d s)
  | "popcnt" => some ([.W16, .W32, .W64], fun _ d s => .popcnt d s)
  | "blsi" => some ([.W32, .W64], fun _ d s => .blsi d s)
  | "blsmsk" => some ([.W32, .W64], fun _ d s => .blsmsk d s)
  | "blsr" => some ([.W32, .W64], fun _ d s => .blsr d s)
  | _ => none

/-- `d, s1, s2` where `s2` is a register or memory operand (`andn`, `pdep`, `pext`). -/
def rrmCtor (mn : String) : Option ((w : Width) → Reg w → Reg w → RegOrMem w → Operation w) :=
  match mn with
  | "andn" => some fun _ d a s => .andn d a s
  | "pdep" => some fun _ d a s => .pdep d a s
  | "pext" => some fun _ d a s => .pext d a s
  | _ => none

def bmi2ShiftCtor (mn : String) : Option ((w : Width) → Reg w → RegOrMem w → Reg w → Operation w) :=
  match mn with
  | "shlx" => some fun _ d s c => .shlx d s c
  | "shrx" => some fun _ d s c => .shrx d s c
  | "sarx" => some fun _ d s c => .sarx d s c
  | "bextr" => some fun _ d s c => .bextr d s c
  | "bzhi" => some fun _ d s c => .bzhi d s c
  | _ => none

/-- A general-purpose instruction. -/
def regularInstr (ctx : Ctx) (mn : String) (ops : List ROpd) : Except String (Option Instr) := do
  let w64 := Width.W64
  if let some mk := aluCtor mn then
    let ⟨w, d, s⟩ ← aluOps ctx mn ops (movLike := mn == "mov")
    if (mn == "cmp" || mn == "test") && ops[0]!.isImm then throw s!"'{mn}' cannot take an immediate first"
    return some (← regular ops w (mk w d s))
  if let some mk := unaryCtor mn then
    let ⟨w, d⟩ ← unaryOp mn ops
    return some (← regular ops w (mk w d))
  if let some mk := shiftCtor mn then
    if ops.length == 1 then
      throw s!"nasm's '{mn}' takes its count: write {mn} x, 1"
    arity mn ops 2
    let w ← needWidth mn [ops[0]!]
    checkHighByte w ops
    let d ← toRM w ops[0]!
    let c ← shiftCount ctx ops[1]!
    return some (← regular ops w (mk w d c))
  if let some mk := btCtor mn then
    arity mn ops 2
    let w ← needWidth mn ops
    if w == .W8 then throw s!"'{mn}' has no 8-bit form"
    let d ← toRM w ops[0]!
    let s ← toOperand ctx w ops[1]! .imm8
    if ops[1]!.isMem then throw s!"the bit offset of '{mn}' is a register or an immediate"
    return some (← regular ops w (mk w d s))
  if let some (ok, mk) := regRMCtor mn then
    let ⟨w, d, s⟩ ← regRM mn ops ok
    return some (← regular ops w (mk w d s))
  if let some mk := bmi2ShiftCtor mn then
    arity mn ops 3
    let w ← needWidth mn ops
    checkWidths mn w [.W32, .W64]
    return some (← regular ops w (mk w (← toReg w ops[0]!) (← toRM w ops[1]!) (← toReg w ops[2]!)))
  if let some mk := rrmCtor mn then
    arity mn ops 3
    let w ← needWidth mn ops
    checkWidths mn w [.W32, .W64]
    return some (← regular ops w (mk w (← toReg w ops[0]!) (← toReg w ops[1]!) (← toRM w ops[2]!)))
  match mn with
  | "imul" =>
    match ops with
    | [s] =>
      let w ← needWidth mn ops
      checkHighByte w ops
      return some (← regular ops w (.imul1 (← toRM w s)))
    | [d, s] =>
      let w ← needWidth mn ops
      checkWidths mn w [.W16, .W32, .W64]
      let d ← toReg w d
      return some (← regular ops w (.imul none (.reg d) (← toOperand ctx w s)))
    | [d, s, i] =>
      let w ← needWidth mn [d, s]
      checkWidths mn w [.W16, .W32, .W64]
      let d ← toReg w d
      let s ← toRM w s
      let i ← immConst ctx (.op w) i
      return some (← regular ops w (.imul (some (.reg d)) s (.imm i)))
    | _ => throw "'imul' takes 1, 2 or 3 operands"
  | "crc32" =>
    arity mn ops 2
    let wd ← needWidth mn [ops[0]!]
    let ws ← match ← ops[1]!.gpWidth? with
      | some ws => pure ws
      | none => throw "the size of the source of 'crc32' is not specified: write byte, word, dword or qword"
    unless (wd == .W32 && ws != .W64) || (wd == .W64 && (ws == .W8 || ws == .W64)) do
      throw "'crc32' takes a source of 8, 16 or 32 bits into a 32-bit register, or of 8 or 64 bits into a 64-bit one"
    checkHighByte wd ops
    return some (← regular ops wd (.crc32 (w' := ws) (← toReg wd ops[0]!) (← toRM ws ops[1]!)))
  | "mulx" =>
    arity mn ops 3
    let w ← needWidth mn ops
    checkWidths mn w [.W32, .W64]
    return some (← regular ops w (.mulx (← toReg w ops[0]!) (← toReg w ops[1]!) (← toRM w ops[2]!)))
  | "rorx" =>
    arity mn ops 3
    let w ← needWidth mn [ops[0]!, ops[1]!]
    checkWidths mn w [.W32, .W64]
    return some (← regular ops w (.rorx (← toReg w ops[0]!) (← toRM w ops[1]!) (← immConst ctx .count ops[2]!)))
  | "shld" | "shrd" =>
    arity mn ops 3
    let w ← needWidth mn [ops[0]!, ops[1]!]
    checkWidths mn w [.W16, .W32, .W64]
    let d ← toRM w ops[0]!
    let s ← toReg w ops[1]!
    let c ← shiftCount ctx ops[2]!
    return some (← regular ops w (if mn == "shld" then .shld d s c else .shrd d s c))
  | "bswap" =>
    arity mn ops 1
    let w ← needWidth mn ops
    if w == .W16 then
      throw "bswap of a 16-bit register is undefined (nasm -Ox writes xchg of its two bytes, -O0 refuses it)"
    checkWidths mn w [.W32, .W64]
    return some (← regular ops w (.bswap (← toReg w ops[0]!)))
  | "xchg" =>
    arity mn ops 2
    if ops.all ROpd.isMem then throw "'xchg' takes no two memory operands"
    let w ← needWidth mn ops
    checkHighByte w ops
    match ops[0]!, ops[1]! with
    | a, b@(.gp _) => return some (← regular ops w (.xchg (← toRM w a) (← toReg w b)))
    | a@(.gp _), b@(.mem ..) => return some (← regular ops w (.xchg (← toRM w b) (← toReg w a)))
    | _, _ => throw "'xchg' takes a register and a register or memory operand"
  | "lea" =>
    arity mn ops 2
    let .mem size a aw := ops[1]! | throw "'lea' takes a memory operand"
    if let some z := size then throw s!"'lea' takes no size keyword ('{z.name}')"
    let w ← needWidth mn [ops[0]!]
    checkWidths mn w [.W16, .W32, .W64]
    return some (.regular aw w (.lea (← toReg w ops[0]!) a))
  | "movsx" | "movsxd" | "movzx" =>
    arity mn ops 2
    let wd ← needWidth mn [ops[0]!]
    let ws ← match ← ops[1]!.gpWidth? with
      | some ws => pure ws
      | none => throw s!"the size of the source of '{mn}' is not specified: write byte, word or dword"
    let ok : List Width := match mn with | "movzx" => [.W8, .W16] | "movsxd" => [.W32] | _ => [.W8, .W16, .W32]
    unless ok.contains ws do
      if mn == "movzx" && ws == .W32 then
        throw "movzx from 32 bits: nasm 3 assembles it as a 32-bit mov (nasm 2 refuses it); write mov r32, r/m32"
      throw s!"'{mn}' does not take a {ws.bits}-bit source"
    unless ws.bits < wd.bits do throw s!"the source of '{mn}' must be narrower than its destination"
    if mn == "movsxd" && wd != .W64 then throw "'movsxd' takes a 64-bit destination"
    checkHighByte wd ops
    let d ← toReg wd ops[0]!
    let s ← toRM ws ops[1]!
    let op : Operation wd := if mn == "movzx" then .movzx (w' := ws) (.reg d) s else .movsx (w' := ws) (.reg d) s
    return some (← regular ops wd op)
  | "push" | "pop" =>
    arity mn ops 1
    let o := ops[0]!
    match o with
    | .imm strict size dist e =>
      if mn == "pop" then throw "'pop' takes a register or memory operand"
      if dist.isSome then throw "'short'/'near' do not apply to 'push'"
      let _ := strict
      let w ← match size with
        | none | some .qword => pure Width.W64
        | some .word => pure Width.W16
        | some z => throw s!"'push {z.name}' has no form in 64-bit mode (push takes a 64-bit or a 16-bit immediate)"
      let c ← e.toConst isRegName ctx.st.scope
      checkRange (.op w) c
      return some (← regular ops w (.push (.imm c)))
    | _ =>
      let w ← needWidth mn ops
      unless w == .W64 || w == .W16 do
        throw s!"'{mn}' takes a 64-bit or 16-bit operand in 64-bit mode, not {w.bits} bits"
      let d ← toRM w o
      if mn == "push" then return some (← regular ops w (.push (.regOrMem d)))
      else return some (← regular ops w (.pop d))
  | "ret" =>
    if !ops.isEmpty then throw "Kraken has no 'ret' with an immediate"
    return some (.regular w64 w64 .ret)
  | "cld" => arity mn ops 0; return some (.regular w64 w64 .cld)
  | "std" => arity mn ops 0; return some (.regular w64 w64 .std)
  | "nop" =>
    match ops with
    | [] => return some (.regular w64 w64 .nop)
    | [o] =>
      -- the multi-byte nop takes an operand that does nothing; Kraken's `nop` has none
      if o.isImm then throw "'nop' takes no immediate"
      let _ ← addrWidth ops
      return some (.regular w64 w64 .nop)
    | _ => throw "'nop' takes at most one operand"
  | "jmp" | "call" =>
    arity mn ops 1
    match ops[0]! with
    | .gp ⟨w, r⟩ =>
      if h : w = .W64 then return some (.regular w64 w64 (if mn == "jmp" then .jmp (.reg (h ▸ r)) else .call (.reg (h ▸ r))))
      else throw s!"'{mn}' through a register takes a 64-bit register"
    | .mem size a aw =>
      if let some z := size then
        unless z == .qword do throw s!"'{mn}' through memory takes a qword in 64-bit mode, not '{z.name}'"
      return some (.regular aw w64 (if mn == "jmp" then .jmp (.mem a) else .call (.mem a)))
    | o =>
      let l ← targetLabel ctx mn (mn == "jmp") o
      return some (.regular w64 w64 (if mn == "jmp" then .jmp (relTarget l) else .call (relTarget l)))
  | "jrcxz" | "jecxz" =>
    arity mn ops 1
    let l ← targetLabel ctx mn true ops[0]!
    return some (.regular (if mn == "jrcxz" then w64 else .W32) w64 (.jrcxz l))
  | "jcxz" => throw "'jcxz' (a 16-bit address) does not exist in 64-bit mode"
  | "prefetcht0" | "prefetcht1" | "prefetcht2" | "prefetchnta" =>
    arity mn ops 1
    let .mem size a aw := ops[0]! | throw s!"'{mn}' takes a memory operand"
    if let some z := size then unless z == .byte do throw s!"'{mn}' takes no '{z.name}'"
    let h : PrefetchLevel := match mn with
      | "prefetcht0" => .t0 | "prefetcht1" => .t1 | "prefetcht2" => .t2 | _ => .nta
    return some (.regular aw w64 (.prefetch h a))
  | _ => pure ()
  -- the families named by a stem and a condition or a width
  if mn.startsWith "loop" then
    if mn.endsWith "w" then throw s!"'{mn}' (a 16-bit address) does not exist in 64-bit mode"
    let cond : Option ZfCond ← match (mn.drop 4).toString with
      | "" => pure none
      | "e" | "z" => pure (some .e)
      | "ne" | "nz" => pure (some .ne)
      | s => throw s!"unknown instruction 'loop{s}'"
    let (lbl, aw) ← match ops with
      | [t] => pure (t, if ctx.pfx.contains "a32" then Width.W32 else .W64)
      | [t, .gp ⟨.W64, .low .rcx _⟩] =>
        if ctx.pfx.contains "a32" then throw "'a32' and rcx disagree" else pure (t, .W64)
      | [t, .gp ⟨.W32, .low .rcx _⟩] => pure (t, .W32)
      | [_, .gp ⟨.W16, .low .rcx _⟩] => throw "'loop' with cx (a 16-bit address) does not exist in 64-bit mode"
      | _ => throw s!"'{mn}' takes a label, and optionally rcx or ecx"
    let l ← targetLabel ctx mn true lbl
    return some (.regular aw w64 (.loop cond l))
  if mn.startsWith "j" then
    if let some cc := condCode? (mn.drop 1).toString then
      arity mn ops 1
      let l ← targetLabel ctx mn true ops[0]!
      return some (.regular w64 w64 (.jcc cc l))
  if mn.startsWith "cmov" then
    if let some cc := condCode? (mn.drop 4).toString then
      let ⟨w, d, s⟩ ← regRM mn ops [.W16, .W32, .W64]
      return some (← regular ops w (.cmovcc cc d s))
  if mn.startsWith "set" then
    if let some cc := condCode? (mn.drop 3).toString then
      arity mn ops 1
      let w := (← gpWidthOf ops).getD .W8
      unless w == .W8 do throw s!"'{mn}' takes an 8-bit operand (nasm assembles {w.bits} bits as an APX instruction, which Kraken does not have)"
      checkHighByte .W8 ops
      return some (← regular ops .W8 (.setcc cc (← toRM .W8 ops[0]!)))
  if (mn.startsWith "movs" || mn.startsWith "stos") && mn.length == 5 then
    let w? : Option Width := match mn.back with
      | 'b' => some .W8 | 'w' => some .W16 | 'd' => some .W32 | 'q' => some .W64 | _ => none
    if let some w := w? then
      if !ops.isEmpty then
        throw s!"'{mn}' with operands is not the string instruction (Kraken has no SSE '{mn}')"
      let rep := ctx.pfx.contains "rep"
      let aw := if ctx.pfx.contains "a32" then Width.W32 else .W64
      return some (.regular aw w (if mn.startsWith "movs" then .movs rep else .stos rep))
  return none

/-- An SSE or AVX instruction. -/
def avxInstr (ctx : Ctx) (mn : String) (ops : List ROpd) : Except String (Option Instr) := do
  let _ := ctx
  let two (enc : Enc) (memDst : Bool) : Except String ((w : AvxWidth) × AvxRegOrMem w × AvxRegOrMem w) := do
    arity mn ops 2
    checkEnc mn enc ops
    if ops[0]!.isMem && ops[1]!.isMem then throw s!"'{mn}' takes no two memory operands"
    if ops[0]!.isMem && !memDst then throw s!"the destination of '{mn}' is a register"
    let w ← avxWidthOf mn ops
    return ⟨w, ← toARM w ops[0]!, ← toARM w ops[1]!⟩
  let three (enc : Enc) : Except String ((w : AvxWidth) × AvxRegOrMem w × AvxRegOrMem w × AvxRegOrMem w) := do
    arity mn ops 3
    checkEnc mn enc ops
    if ops[0]!.isMem || ops[1]!.isMem then throw s!"'{mn}' takes registers but for its last source"
    let w ← avxWidthOf mn ops
    return ⟨w, ← toARM w ops[0]!, ← toARM w ops[1]!, ← toARM w ops[2]!⟩
  let imm8 (o : ROpd) : Except String ConstExpr := immConst ctx .imm8 o
  let count (o : ROpd) : Except String AvxShiftCount := do
    match o with
    | .imm .. => return .imm8 (← immConst ctx .count o)
    | .avx ⟨.W128, _⟩ | .mem .. =>
      if let .mem (some z) .. := o then
        unless z == .oword do throw s!"a packed shift count is xmm or oword memory, not '{z.name}'"
      return .regOrMem (← toARM .W128 o)
    | o => throw s!"a packed shift count is an immediate, an xmm register or memory, not {o.describe}"
  match mn with
  | "movups" => let ⟨w, d, s⟩ ← two .sse true; return some (← avx ops w (.movups d s))
  | "movaps" => let ⟨w, d, s⟩ ← two .sse true; return some (← avx ops w (.movaps d s))
  | "movdqu" => let ⟨w, d, s⟩ ← two .sse true; return some (← avx ops w (.movdqu d s))
  | "movdqa" => let ⟨w, d, s⟩ ← two .sse true; return some (← avx ops w (.movdqa d s))
  | "addps" => let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.addps d s))
  | "subps" => let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.subps d s))
  | "pshufb" => let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.pshufb d s))
  | "pand" => let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.pand d s))
  | "pandn" => let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.pandn d s))
  | "por" => let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.por d s))
  | "pxor" => let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.pxor d s))
  | "sha256msg1" => let ⟨w, d, s⟩ ← two .sse false
                    if h : w = .W128 then return some (← avx ops .W128 (.sha256msg1 (h ▸ d) (h ▸ s)))
                    else throw "sha256msg1 takes xmm"
  | "sha256msg2" => let ⟨w, d, s⟩ ← two .sse false
                    if h : w = .W128 then return some (← avx ops .W128 (.sha256msg2 (h ▸ d) (h ▸ s)))
                    else throw "sha256msg2 takes xmm"
  | "sha1nexte" | "sha1msg1" | "sha1msg2" =>
    let ⟨w, d, s⟩ ← two .sse false
    if h : w = .W128 then
      let d := h ▸ d; let s := h ▸ s
      return some (← avx ops .W128 (match mn with
        | "sha1nexte" => .sha1nexte d s | "sha1msg1" => .sha1msg1 d s | _ => .sha1msg2 d s))
    else throw s!"{mn} takes xmm"
  | "aesenc" => let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.aesenc d s))
  | "aesenclast" => let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.aesenclast d s))
  | "aesdec" => let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.aesdec d s))
  | "aesdeclast" => let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.aesdeclast d s))
  | "aesimc" => let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.aesimc d s))
  | "gf2p8mulb" => let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.gf2p8mulb d s))
  | "pmulhw" => let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.pmulhw d s))
  | "pmuludq" => let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.pmuludq d s))
  | "ptest" => let ⟨w, a, b⟩ ← two .sse false; return some (← avx ops w (.ptest a b))
  | "pblendvb" =>
    let ops' ← match ops with
      | [d, s] => pure [d, s]
      | [d, s, .avx ⟨.W128, .xmm .mm0⟩] => pure [d, s]
      | [_, _, _] => throw "the third operand of pblendvb is xmm0"
      | _ => throw "'pblendvb' takes 2 or 3 operands"
    checkEnc mn .sse ops'
    if ops'[0]!.isMem then throw "the destination of 'pblendvb' is a register"
    let w ← avxWidthOf mn ops'
    return some (← avx ops' w (.pblendvb (← toARM w ops'[0]!) (← toARM w ops'[1]!)))
  | "pslldq" | "psrldq" =>
    arity mn ops 2
    checkEnc mn .sse ops
    if ops[0]!.isMem then throw s!"the destination of '{mn}' is a register"
    let d ← toARM .W128 ops[0]!
    let i ← imm8 ops[1]!
    return some (← avx ops .W128 (if mn == "pslldq" then .pslldq d i else .psrldq d i))
  | "movd" | "movq" =>
    let n : Width := if mn == "movd" then .W32 else .W64
    arity mn ops 2
    checkEnc mn .sse ops
    match ops[0]!, ops[1]! with
    | .avx ⟨.W128, d⟩, .avx ⟨.W128, s⟩ =>
      if n != .W64 then throw "'movd' takes no two xmm registers"
      return some (.avx .W64 .W128 (.movq d s))
    | .avx ⟨.W128, d⟩, s =>
      checkMemBits mn s n.bits
      return some (← avx ops .W128 (.movIn n d (← toRM n s)))
    | d, .avx ⟨.W128, s⟩ =>
      checkMemBits mn d n.bits
      return some (← avx ops .W128 (.movOut n (← toRM n d) s))
    | _, _ => throw s!"'{mn}' takes an xmm register and a {n.bits}-bit register or memory operand"
  | "sha256rnds2" =>
    let ops' ← match ops with
      | [d, s] => pure [d, s]
      | [d, s, .avx ⟨.W128, .xmm .mm0⟩] => pure [d, s]
      | [_, _, _] => throw "the third operand of sha256rnds2 is xmm0"
      | _ => throw "'sha256rnds2' takes 2 or 3 operands"
    checkEnc mn .sse ops'
    if ops'[0]!.isMem then throw "the destination of 'sha256rnds2' is a register"
    return some (← avx ops' .W128 (.sha256rnds2 (← toARM .W128 ops'[0]!) (← toARM .W128 ops'[1]!)))
  | "pshufd" | "palignr" | "pblendw" | "pclmulqdq" | "aeskeygenassist" | "sha1rnds4" | "gf2p8affineqb"
  | "gf2p8affineinvqb" | "pshufhw" | "pshuflw" =>
    arity mn ops 3
    checkEnc mn .sse ops
    if ops[0]!.isMem then throw s!"the destination of '{mn}' is a register"
    let d ← toARM .W128 ops[0]!
    let s ← toARM .W128 ops[1]!
    let i ← imm8 ops[2]!
    return some (← avx ops .W128 (match mn with
      | "pshufd" => .pshufd d s i | "palignr" => .palignr d s i | "pblendw" => .pblendw d s i
      | "pclmulqdq" => .pclmulqdq d s i | "aeskeygenassist" => .aeskeygenassist d s i
      | "sha1rnds4" => .sha1rnds4 d s i | "gf2p8affineqb" => .gf2p8affineqb d s i
      | "pshufhw" => .pshufhw d s i | "pshuflw" => .pshuflw d s i
      | _ => .gf2p8affineinvqb d s i))
  -- nasm's and GNU's names of `pclmulqdq` with its four immediates
  | "pclmullqlqdq" | "pclmulhqlqdq" | "pclmullqhqdq" | "pclmulhqhqdq" =>
    arity mn ops 2
    checkEnc mn .sse ops
    if ops[0]!.isMem then throw s!"the destination of '{mn}' is a register"
    let i : Int64 := match mn with
      | "pclmullqlqdq" => 0x00 | "pclmulhqlqdq" => 0x01 | "pclmullqhqdq" => 0x10 | _ => 0x11
    return some (← avx ops .W128 (.pclmulqdq (← toARM .W128 ops[0]!) (← toARM .W128 ops[1]!) (.int64 i)))
  | "vmovups" => let ⟨w, d, s⟩ ← two .vexEvex true; return some (← avx ops w (.vmovups d s))
  | "vmovaps" => let ⟨w, d, s⟩ ← two .vexEvex true; return some (← avx ops w (.vmovaps d s))
  | "vmovdqa" => let ⟨w, d, s⟩ ← two .vex true; return some (← avx ops w (.vmovdqa d s))
  | "vmovdqu" => let ⟨w, d, s⟩ ← two .vex true; return some (← avx ops w (.vmovdqu d s))
  | "vmovdqa64" => let ⟨w, d, s⟩ ← two .evex true; return some (← avx ops w (.vmovdqa d s))
  | "vmovdqu8" | "vmovdqu16" | "vmovdqu64" => let ⟨w, d, s⟩ ← two .evex true; return some (← avx ops w (.vmovdqu d s))
  | "vmovdqu32" => let ⟨w, d, s⟩ ← two .evex true; return some (← avx ops w (.vmovdqu32 d s))
  | "vmovdqa32" => let ⟨w, d, s⟩ ← two .evex true; return some (← avx ops w (.vmovdqa32 d s))
  | "vpshufb" => let ⟨w, d, a, b⟩ ← three .vexEvex; return some (← avx ops w (.vpshufb d a b))
  | "vpand" => let ⟨w, d, a, b⟩ ← three .vex; return some (← avx ops w (.vpand d a b))
  | "vpandn" => let ⟨w, d, a, b⟩ ← three .vex; return some (← avx ops w (.vpandn d a b))
  | "vpor" => let ⟨w, d, a, b⟩ ← three .vex; return some (← avx ops w (.vpor d a b))
  | "vpxor" => let ⟨w, d, a, b⟩ ← three .vex; return some (← avx ops w (.vpxor d a b))
  | "vpternlogd" =>
    arity mn ops 4
    checkEnc mn .evex ops
    if ops[0]!.isMem || ops[1]!.isMem then throw s!"'{mn}' takes registers but for its last source"
    let w ← avxWidthOf mn (ops.take 3)
    return some (← avx ops w (.vpternlogd (← toARM w ops[0]!) (← toARM w ops[1]!) (← toARM w ops[2]!) (← imm8 ops[3]!)))
  | "vshufps" =>
    arity mn ops 4
    checkEnc mn .vexEvex ops
    if ops[0]!.isMem || ops[1]!.isMem then throw s!"'{mn}' takes registers but for its last source"
    let w ← avxWidthOf mn (ops.take 3)
    return some (← avx ops w (.vshufps (← toARM w ops[0]!) (← toARM w ops[1]!) (← toARM w ops[2]!) (← imm8 ops[3]!)))
  | "vinserti64x4" =>
    arity mn ops 4
    checkEnc mn .evex ops
    if ops[0]!.isMem || ops[1]!.isMem then throw s!"'{mn}' takes registers but for its last source"
    let w ← avxWidthOf mn (ops.take 2)
    unless w == .W512 do throw "'vinserti64x4' takes zmm registers"
    if let .mem (some z) .. := ops[2]! then unless z == .yword do throw s!"the source of 'vinserti64x4' is ymm or yword memory, not '{z.name}'"
    return some (← avx ops .W512 (.vinserti64x4 (← toARM .W512 ops[0]!) (← toARM .W512 ops[1]!) (← toARM .W256 ops[2]!) (← imm8 ops[3]!)))
  | "vperm2i128" =>
    arity mn ops 4
    checkEnc mn .vex ops
    if ops[0]!.isMem || ops[1]!.isMem then throw s!"'{mn}' takes registers but for its last source"
    let w ← avxWidthOf mn (ops.take 3)
    unless w == .W256 do throw "'vperm2i128' takes ymm registers"
    return some (← avx ops .W256 (.vperm2i128 (← toARM .W256 ops[0]!) (← toARM .W256 ops[1]!) (← toARM .W256 ops[2]!) (← imm8 ops[3]!)))
  | "vmovd" | "vmovq" =>
    let n : Width := if mn == "vmovd" then .W32 else .W64
    arity mn ops 2
    checkEnc mn .vexEvex ops
    match ops[0]!, ops[1]! with
    | .avx ⟨.W128, d⟩, .avx ⟨.W128, s⟩ =>
      if n != .W64 then throw "'vmovd' takes no two xmm registers"
      return some (.avx .W64 .W128 (.vmovq d s))
    | .avx ⟨.W128, d⟩, s =>
      if let .mem (some z) .. := s then
        unless z.width? == some n do throw s!"'{mn}' moves {n.bits} bits, not '{z.name}'"
      return some (← avx ops .W128 (.vmovIn n d (← toRM n s)))
    | d, .avx ⟨.W128, s⟩ =>
      if let .mem (some z) .. := d then
        unless z.width? == some n do throw s!"'{mn}' moves {n.bits} bits, not '{z.name}'"
      return some (← avx ops .W128 (.vmovOut n (← toRM n d) s))
    | _, _ => throw s!"'{mn}' takes an xmm register and a {n.bits}-bit register or memory operand"
  | "vzeroupper" => arity mn ops 0; return some (.avx .W64 .W128 .vzeroupper)
  -- Graken S1: the VEX forms of the integer, AES, PCLMULQDQ and GFNI instructions, and AVX2's permutes,
  -- broadcasts, blends and variable shifts. They take the VEX registers (xmm0..xmm15, ymm0..ymm15).
  | "vpmulhw" | "vpmuludq" | "vaesenc" | "vaesenclast" | "vaesdec" | "vaesdeclast" | "vgf2p8mulb" | "vpermd" =>
    let ⟨w, d, a, b⟩ ← three .vex
    if mn == "vpermd" && w != .W256 then throw "'vpermd' takes ymm registers"
    return some (← avx ops w (match mn with
      | "vpmulhw" => .vpmulhw d a b | "vpmuludq" => .vpmuludq d a b | "vaesenc" => .vaesenc d a b
      | "vaesenclast" => .vaesenclast d a b | "vaesdec" => .vaesdec d a b | "vaesdeclast" => .vaesdeclast d a b
      | "vgf2p8mulb" => .vgf2p8mulb d a b | _ => .vperm .W32 d a b))
  | "vaesimc" =>
    let ⟨w, d, s⟩ ← two .vex false
    unless w == .W128 do throw "'vaesimc' takes xmm registers"
    return some (← avx ops w (.vaesimc d s))
  | "vptest" => let ⟨w, a, b⟩ ← two .vex false; return some (← avx ops w (.vptest a b))
  | "vpshufd" | "vpshufhw" | "vpshuflw" | "vaeskeygenassist" | "vpermq" | "vpslldq" | "vpsrldq" =>
    arity mn ops 3
    checkEnc mn .vex ops
    if ops[0]!.isMem then throw s!"the destination of '{mn}' is a register"
    let w ← avxWidthOf mn (ops.take 2)
    if mn == "vaeskeygenassist" && w != .W128 then throw "'vaeskeygenassist' takes xmm registers"
    if mn == "vpermq" && w != .W256 then throw "'vpermq' takes ymm registers"
    let d ← toARM w ops[0]!
    let s ← toARM w ops[1]!
    let i ← imm8 ops[2]!
    return some (← avx ops w (match mn with
      | "vpshufd" => .vpshufd d s i | "vpshufhw" => .vpshufhw d s i | "vpshuflw" => .vpshuflw d s i
      | "vaeskeygenassist" => .vaeskeygenassist d s i | "vpermq" => .vpermq d s i
      | "vpslldq" => .vpslldq d s i | _ => .vpsrldq d s i))
  | "vpalignr" | "vpblendw" | "vpclmulqdq" | "vgf2p8affineqb" | "vgf2p8affineinvqb" | "vpblendd" =>
    arity mn ops 4
    checkEnc mn .vex ops
    if ops[0]!.isMem || ops[1]!.isMem then throw s!"'{mn}' takes registers but for its last source"
    let w ← avxWidthOf mn (ops.take 3)
    let d ← toARM w ops[0]!
    let a ← toARM w ops[1]!
    let b ← toARM w ops[2]!
    let i ← imm8 ops[3]!
    return some (← avx ops w (match mn with
      | "vpalignr" => .vpalignr d a b i | "vpblendw" => .vpblendw d a b i | "vpclmulqdq" => .vpclmulqdq d a b i
      | "vgf2p8affineqb" => .vgf2p8affineqb d a b i | "vgf2p8affineinvqb" => .vgf2p8affineinvqb d a b i
      | _ => .vpblendd d a b i))
  | "vpclmullqlqdq" | "vpclmulhqlqdq" | "vpclmullqhqdq" | "vpclmulhqhqdq" =>
    let ⟨w, d, a, b⟩ ← three .vex
    let i : Int64 := match mn with
      | "vpclmullqlqdq" => 0x00 | "vpclmulhqlqdq" => 0x01 | "vpclmullqhqdq" => 0x10 | _ => 0x11
    return some (← avx ops w (.vpclmulqdq d a b (.int64 i)))
  | "vpblendvb" =>
    arity mn ops 4
    checkEnc mn .vex ops
    if ops[0]!.isMem || ops[1]!.isMem || ops[3]!.isMem then
      throw "'vpblendvb' takes registers but for its second source"
    let w ← avxWidthOf mn ops
    return some (← avx ops w (.vpblendvb (← toARM w ops[0]!) (← toARM w ops[1]!) (← toARM w ops[2]!) (← toAReg w ops[3]!)))
  | "vinserti128" =>
    arity mn ops 4
    checkEnc mn .vex ops
    if ops[0]!.isMem || ops[1]!.isMem then throw s!"'{mn}' takes registers but for its last source"
    let w ← avxWidthOf mn (ops.take 2)
    unless w == .W256 do throw "'vinserti128' takes ymm registers"
    checkMemBits mn ops[2]! 128
    return some (← avx ops .W256 (.vinserti128 (← toARM .W256 ops[0]!) (← toARM .W256 ops[1]!) (← toARM .W128 ops[2]!) (← imm8 ops[3]!)))
  | "vextracti128" =>
    arity mn ops 3
    checkEnc mn .vex ops
    let .avx ⟨.W256, s⟩ := ops[1]! | throw "the source of 'vextracti128' is a ymm register"
    checkMemBits mn ops[0]! 128
    return some (← avx ops .W256 (.vextracti128 (← toARM .W128 ops[0]!) s (← imm8 ops[2]!)))
  | _ => pure ()
  -- lane-suffixed families
  let lane (stem : String) : Option Width :=
    if mn.startsWith stem then laneOf? (mn.drop stem.length).toString else none
  let bwdq (stem : String) : Option Width :=
    if mn.startsWith stem then
      match (mn.drop stem.length).toString with
      | "b" => some .W8 | "w" => some .W16 | "d" => some .W32 | "q" => some .W64 | _ => none
    else none
  let unpack (stem : String) : Option Width :=
    if mn.startsWith stem then
      match (mn.drop stem.length).toString with
      | "bw" => some .W8 | "wd" => some .W16 | "dq" => some .W32 | "qdq" => some .W64 | _ => none
    else none
  let _ := lane
  let packW (stem : String) : Option Width :=
    if mn.startsWith stem then
      match (mn.drop stem.length).toString with
      | "wb" => some .W16 | "dw" => some .W32 | _ => none
    else none
  let extend (stem : String) : Option (Width × Width) :=
    if mn.startsWith stem then
      match (mn.drop stem.length).toString with
      | "bw" => some (.W8, .W16) | "bd" => some (.W8, .W32) | "bq" => some (.W8, .W64)
      | "wd" => some (.W16, .W32) | "wq" => some (.W16, .W64) | "dq" => some (.W32, .W64) | _ => none
    else none
  if let some n := bwdq "psub" then
    let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.psub n d s))
  if let some n := bwdq "pmull" then
    unless n == .W16 || n == .W32 do throw s!"unknown instruction '{mn}'"
    let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.pmull n d s))
  if let some n := bwdq "pcmpeq" then
    let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.pcmpeq n d s))
  if let some n := bwdq "pcmpgt" then
    let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.pcmpgt n d s))
  for stem in ["pminu", "pmins", "pmaxu", "pmaxs"] do
    if let some n := bwdq stem then
      if n == .W64 then throw s!"unknown instruction '{mn}'"
      let ⟨w, d, s⟩ ← two .sse false
      return some (← avx ops w (match stem with
        | "pminu" => .pminu n d s | "pmins" => .pmins n d s | "pmaxu" => .pmaxu n d s | _ => .pmaxs n d s))
  if let some n := packW "packss" then
    let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.packss n d s))
  if let some n := packW "packus" then
    let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.packus n d s))
  if let some n := bwdq "pextr" then
    arity mn ops 3
    checkEnc mn .sse ops
    let .avx ⟨.W128, src⟩ := ops[1]! | throw s!"the source of '{mn}' is an xmm register"
    let ⟨_, d⟩ ← laneGp mn n ops[0]!
    return some (← avx ops .W128 (.pextr n d src (← imm8 ops[2]!)))
  if let some n := bwdq "pinsr" then
    arity mn ops 3
    checkEnc mn .sse ops
    let .avx ⟨.W128, d⟩ := ops[0]! | throw s!"the destination of '{mn}' is an xmm register"
    let ⟨_, s⟩ ← laneGp mn n ops[1]!
    return some (← avx ops .W128 (.pinsr n d s (← imm8 ops[2]!)))
  if let some (n, m) := extend "pmovzx" <|> extend "pmovsx" then
    arity mn ops 2
    checkEnc mn .sse ops
    if ops[0]!.isMem then throw s!"the destination of '{mn}' is a register"
    let d ← toARM .W128 ops[0]!
    checkMemBits mn ops[1]! (128 / m.bits * n.bits)
    let s ← match ops[1]! with
      | .avx ⟨.W128, r⟩ => pure (AvxRegOrMem.avx r)
      | .mem _ a _ => pure (AvxRegOrMem.mem a)
      | o => throw s!"the source of '{mn}' is an xmm register or memory, not {o.describe}"
    return some (← avx ops .W128 (if mn.startsWith "pmovzx" then .pmovzx n m d s else .pmovsx n m d s))
  if let some n := bwdq "padd" then
    let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.padd n d s))
  if let some n := unpack "punpckl" then
    let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.punpckl n d s))
  if let some n := unpack "punpckh" then
    let ⟨w, d, s⟩ ← two .sse false; return some (← avx ops w (.punpckh n d s))
  if let some n := bwdq "psll" <|> bwdq "psrl" <|> bwdq "psra" then
    if n == .W8 || (mn.startsWith "psra" && n == .W64) then throw s!"unknown instruction '{mn}'"
    arity mn ops 2
    checkEnc mn .sse ops
    if ops[0]!.isMem then throw s!"the destination of '{mn}' is a register"
    let d ← toARM .W128 ops[0]!
    let c ← count ops[1]!
    return some (← avx ops .W128 (if mn.startsWith "psll" then .psll n d c
      else if mn.startsWith "psrl" then .psrl n d c else .psra n d c))
  if let some n := bwdq "vpadd" then
    let ⟨w, d, a, b⟩ ← three .vexEvex; return some (← avx ops w (.vpadd n d a b))
  if let some n := bwdq "vpermi2" then
    let ⟨w, d, a, b⟩ ← three .evex; return some (← avx ops w (.vpermi2 n d a b))
  if let some n := unpack "vpunpckl" then
    let ⟨w, d, a, b⟩ ← three .vexEvex; return some (← avx ops w (.vpunpckl n d a b))
  if let some n := unpack "vpunpckh" then
    let ⟨w, d, a, b⟩ ← three .vexEvex; return some (← avx ops w (.vpunpckh n d a b))
  if let some n := bwdq "vpror" then
    unless n == .W32 || n == .W64 do throw s!"unknown instruction '{mn}'"
    arity mn ops 3
    checkEnc mn .evex ops
    if ops[0]!.isMem then throw s!"the destination of '{mn}' is a register"
    let w ← avxWidthOf mn (ops.take 2)
    return some (← avx ops w (.vpror n (← toARM w ops[0]!) (← toARM w ops[1]!) (← imm8 ops[2]!)))
  if let some n := bwdq "vpsll" <|> bwdq "vpsrl" <|> bwdq "vpsra" then
    if n == .W8 then throw s!"unknown instruction '{mn}'"
    let sra := mn.startsWith "vpsra"
    if sra && n == .W64 then throw s!"'{mn}' (EVEX only) is not supported"
    arity mn ops 3
    checkEnc mn (if sra then .vex else .vexEvex) ops
    if ops[0]!.isMem then throw s!"the destination of '{mn}' is a register"
    let w ← avxWidthOf mn (ops.take 2)
    let d ← toARM w ops[0]!
    let s ← toARM w ops[1]!
    let c ← count ops[2]!
    return some (← avx ops w (if mn.startsWith "vpsll" then .vpsll n d s c
      else if sra then .vpsra n d s c else .vpsrl n d s c))
  -- Graken S1: the VEX lane families
  if let some n := bwdq "vpsub" then
    let ⟨w, d, a, b⟩ ← three .vex; return some (← avx ops w (.vpsub n d a b))
  if let some n := bwdq "vpmull" then
    unless n == .W16 || n == .W32 do throw s!"unknown instruction '{mn}'"
    let ⟨w, d, a, b⟩ ← three .vex; return some (← avx ops w (.vpmull n d a b))
  if let some n := bwdq "vpcmpeq" then
    let ⟨w, d, a, b⟩ ← three .vex; return some (← avx ops w (.vpcmpeq n d a b))
  if let some n := bwdq "vpcmpgt" then
    let ⟨w, d, a, b⟩ ← three .vex; return some (← avx ops w (.vpcmpgt n d a b))
  for stem in ["vpminu", "vpmins", "vpmaxu", "vpmaxs"] do
    if let some n := bwdq stem then
      if n == .W64 then throw s!"'{mn}' (EVEX only) is not supported"
      let ⟨w, d, a, b⟩ ← three .vex
      return some (← avx ops w (match stem with
        | "vpminu" => .vpminu n d a b | "vpmins" => .vpmins n d a b | "vpmaxu" => .vpmaxu n d a b
        | _ => .vpmaxs n d a b))
  if let some n := packW "vpackss" then
    let ⟨w, d, a, b⟩ ← three .vex; return some (← avx ops w (.vpackss n d a b))
  if let some n := packW "vpackus" then
    let ⟨w, d, a, b⟩ ← three .vex; return some (← avx ops w (.vpackus n d a b))
  for stem in ["vpsllv", "vpsrlv", "vpsrav"] do
    if let some n := bwdq stem then
      unless n == .W32 || (n == .W64 && stem != "vpsrav") do throw s!"'{mn}' (EVEX only) is not supported"
      let ⟨w, d, a, b⟩ ← three .vex
      return some (← avx ops w (match stem with
        | "vpsllv" => .vpsllv n d a b | "vpsrlv" => .vpsrlv n d a b | _ => .vpsrav n d a b))
  if let some n := bwdq "vpextr" then
    arity mn ops 3
    checkEnc mn .vex ops
    let .avx ⟨.W128, src⟩ := ops[1]! | throw s!"the source of '{mn}' is an xmm register"
    let ⟨_, d⟩ ← laneGp mn n ops[0]!
    return some (← avx ops .W128 (.vpextr n d src (← imm8 ops[2]!)))
  if let some n := bwdq "vpinsr" then
    arity mn ops 4
    checkEnc mn .vex ops
    let .avx ⟨.W128, d⟩ := ops[0]! | throw s!"the destination of '{mn}' is an xmm register"
    let .avx ⟨.W128, a⟩ := ops[1]! | throw s!"the first source of '{mn}' is an xmm register"
    let ⟨_, s⟩ ← laneGp mn n ops[2]!
    return some (← avx ops .W128 (.vpinsr n d a s (← imm8 ops[3]!)))
  if let some (n, m) := extend "vpmovzx" <|> extend "vpmovsx" then
    arity mn ops 2
    checkEnc mn .vex ops
    if ops[0]!.isMem then throw s!"the destination of '{mn}' is a register"
    let w ← avxWidthOf mn [ops[0]!]
    let d ← toARM w ops[0]!
    checkMemBits mn ops[1]! (w.bits / m.bits * n.bits)
    let s ← match ops[1]! with
      | .avx ⟨.W128, r⟩ => pure (AvxRegOrMem.avx r)
      | .mem _ a _ => pure (AvxRegOrMem.mem a)
      | o => throw s!"the source of '{mn}' is an xmm register or memory, not {o.describe}"
    return some (← avx ops w (if mn.startsWith "vpmovzx" then .vpmovzx n m d s else .vpmovsx n m d s))
  if let some n := bwdq "vpbroadcast" then
    arity mn ops 2
    checkEnc mn .vex ops
    if ops[0]!.isMem then throw s!"the destination of '{mn}' is a register"
    let w ← avxWidthOf mn [ops[0]!]
    let d ← toARM w ops[0]!
    checkMemBits mn ops[1]! n.bits
    let s ← match ops[1]! with
      | .avx ⟨.W128, r⟩ => pure (AvxRegOrMem.avx r)
      | .mem _ a _ => pure (AvxRegOrMem.mem a)
      | o => throw s!"the source of '{mn}' is an xmm register or memory, not {o.describe}"
    return some (← avx ops w (.vpbroadcast n d s))
  return none

/-- The prefixes the reader takes before an instruction. -/
def knownPrefixes : List String := ["rep", "a32"]

/-- One instruction: its prefixes, mnemonic (any case) and operands. -/
def readInstr (st : State) (pfx : List String) (mnemonic : String) (opds : List Opd) : Except String Instr := do
  let mn := lower mnemonic
  for p in pfx do
    unless knownPrefixes.contains p do
      throw s!"the prefix '{p}' is not supported (Kraken's syntax has rep and a 32-bit address size only)"
  let ops ← opds.mapM (resolveOpd st)
  let ctx : Ctx := { st, pfx }
  let isString := (mn.startsWith "movs" || mn.startsWith "stos") && mn.length == 5 && ops.isEmpty
  let isLoop := mn.startsWith "loop"
  if pfx.contains "rep" && !isString then throw s!"'rep' applies to movs and stos only"
  if pfx.contains "a32" && !isString && !isLoop then
    throw s!"'a32' applies to movs, stos and loop only (elsewhere a 32-bit register in the address says it)"
  if let some i ← regularInstr ctx mn ops then return i
  if let some i ← avxInstr ctx mn ops then return i
  throw s!"'{mnemonic}' is not an instruction of Kraken's syntax"

end Graken.Nasm
