-- Graken's own file (Apache License 2.0; see NOTICE), not from Doppio: X86WP's rules for the
-- bit-manipulation, carry-chain, bit-count and CRC32 instructions.
module

public import X86WP.Rules.Div
public meta import X86WP.Attr
public import X86WP.Attr

open Kraken.X64

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Rules for bit manipulation, carry chains, bit counts and CRC32

The step rules of `xstep` for BMI1 (`andn`, `bextr`, `blsi`, `blsmsk`, `blsr`, `tzcnt`), BMI2 (`bzhi`, `mulx`,
`pdep`, `pext`, `rorx`, `sarx`, `shlx`, `shrx`), ADX (`adcx`, `adox`), `lzcnt`, `popcnt` and `crc32`, in the
style of X86WP's rules (`X86WP/Rules/Int2.lean`, `X86WP/Rules/Gap/Bits.lean`). These instructions write a
register: each rule takes the fact `WrM` of that write (`WrM.reg64`, `WrM.reg32`, ...) and the continuation,
for every value of the flags the instruction leaves undefined. A count in an immediate is a number
(`.int64 c`).
-/

namespace X86WP

variable [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
  {s : MachineData} {M : DataMem → Prop}

/-! ## BMI1 and BMI2 -/

/-- `andn src2, src1, dst`: `dst := ~src1 & src2`; `zf` and `sf` of the result, `cf` and `of` clear, `af` and
`pf` undefined. -/
@[xrule] theorem wpS_andn {asz w : Width} {dst src1 : Reg w} {src2 : RegOrMem w} {b : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hb : RdM asz s M src2 b) (hw : WrM asz s M (.reg dst) (~~~(s.regs.get src1) &&& b) s' M')
    (h : ∀ st : StatusFlags, wpS rest Q E { s' with status := { st with
      zf := (~~~(s.regs.get src1) &&& b) == 0, sf := (~~~(s.regs.get src1) &&& b).msb, cf := false,
      of := false } } M') :
    wpS (.instr (.regular asz w (.andn dst src1 src2)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine hb m hm _ _ _ ?_
  intro st
  refine WrM.setReg hw hm s.status (fun y => .done ⟨{ y with status := { st with
      zf := (~~~(s.regs.get src1) &&& b) == 0, sf := (~~~(s.regs.get src1) &&& b).msb, cf := false,
      of := false } }, Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
  exact Or.inl ⟨rfl, h st m' hm'⟩

/-- The field `bextr` extracts from `a`: `len` bits from bit `start`, the two low bytes of the control. -/
def bextrV {w : Width} (a c : w.type) : w.type :=
  BitVec.ofNat _ ((a.toNat >>> (c.extractLsb' 0 8).toNat) % 2 ^ (c.extractLsb' 8 8).toNat)

/-- `bextr ctl, src, dst`: the field of `src` that the control register gives; `zf` of the result, `cf` and
`of` clear, `af`, `sf` and `pf` undefined. -/
@[xrule] theorem wpS_bextr {asz w : Width} {dst ctl : Reg w} {src : RegOrMem w} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : RdM asz s M src a) (hw : WrM asz s M (.reg dst) (bextrV a (s.regs.get ctl)) s' M')
    (h : ∀ st : StatusFlags, wpS rest Q E { s' with status := { st with
      zf := bextrV a (s.regs.get ctl) == 0, cf := false, of := false } } M') :
    wpS (.instr (.regular asz w (.bextr dst src ctl)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  intro st
  refine WrM.setReg hw hm s.status (fun y => .done ⟨{ y with status := { st with
      zf := bextrV a (s.regs.get ctl) == 0, cf := false, of := false } }, Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
  exact Or.inl ⟨rfl, h st m' hm'⟩

/-- `blsi src, dst`: the lowest set bit of `src`; `zf` and `sf` of the result, `cf` whether `src` is
nonzero, `of` clear, `af` and `pf` undefined. -/
@[xrule] theorem wpS_blsi {asz w : Width} {dst : Reg w} {src : RegOrMem w} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : RdM asz s M src a) (hw : WrM asz s M (.reg dst) ((-a) &&& a) s' M')
    (h : ∀ st : StatusFlags, wpS rest Q E { s' with status := { st with
      zf := ((-a) &&& a) == 0, sf := ((-a) &&& a).msb, cf := a != 0, of := false } } M') :
    wpS (.instr (.regular asz w (.blsi dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  intro st
  refine WrM.setReg hw hm s.status (fun y => .done ⟨{ y with status := { st with
      zf := ((-a) &&& a) == 0, sf := ((-a) &&& a).msb, cf := a != 0, of := false } }, Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
  exact Or.inl ⟨rfl, h st m' hm'⟩

/-- `blsmsk src, dst`: the bits of `src` up to its lowest set bit; `sf` of the result, `cf` whether `src` is
zero, `zf` and `of` clear, `af` and `pf` undefined. -/
@[xrule] theorem wpS_blsmsk {asz w : Width} {dst : Reg w} {src : RegOrMem w} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : RdM asz s M src a) (hw : WrM asz s M (.reg dst) ((a - 1) ^^^ a) s' M')
    (h : ∀ st : StatusFlags, wpS rest Q E { s' with status := { st with
      zf := false, sf := ((a - 1) ^^^ a).msb, cf := a == 0, of := false } } M') :
    wpS (.instr (.regular asz w (.blsmsk dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  intro st
  refine WrM.setReg hw hm s.status (fun y => .done ⟨{ y with status := { st with
      zf := false, sf := ((a - 1) ^^^ a).msb, cf := a == 0, of := false } }, Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
  exact Or.inl ⟨rfl, h st m' hm'⟩

/-- `blsr src, dst`: `src` with its lowest set bit cleared; `zf` and `sf` of the result, `cf` whether `src` is
zero, `of` clear, `af` and `pf` undefined. -/
@[xrule] theorem wpS_blsr {asz w : Width} {dst : Reg w} {src : RegOrMem w} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : RdM asz s M src a) (hw : WrM asz s M (.reg dst) ((a - 1) &&& a) s' M')
    (h : ∀ st : StatusFlags, wpS rest Q E { s' with status := { st with
      zf := ((a - 1) &&& a) == 0, sf := ((a - 1) &&& a).msb, cf := a == 0, of := false } } M') :
    wpS (.instr (.regular asz w (.blsr dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  intro st
  refine WrM.setReg hw hm s.status (fun y => .done ⟨{ y with status := { st with
      zf := ((a - 1) &&& a) == 0, sf := ((a - 1) &&& a).msb, cf := a == 0, of := false } }, Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
  exact Or.inl ⟨rfl, h st m' hm'⟩

/-- The value `bzhi` leaves: `a` with the bits from `n` up cleared, `a` itself for `n` past the width. -/
def bzhiV {w : Width} (a : w.type) (n : Nat) : w.type := if n < w.bits then BitVec.ofNat _ (a.toNat % 2 ^ n) else a

/-- `bzhi idx, src, dst`: `src` with the bits from the low byte `n` of `idx` up cleared; `zf` and `sf` of the
result, `cf` whether `n` is past the width, `of` clear, `af` and `pf` undefined. -/
@[xrule] theorem wpS_bzhi {asz w : Width} {dst idx : Reg w} {src : RegOrMem w} {a : w.type} {n : Nat}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : ((s.regs.get idx).extractLsb' 0 8).toNat = n)
    (ha : RdM asz s M src a) (hw : WrM asz s M (.reg dst) (bzhiV a n) s' M')
    (h : ∀ st : StatusFlags, wpS rest Q E { s' with status := { st with
      zf := bzhiV a n == 0, sf := (bzhiV a n).msb, cf := decide (w.bits ≤ n), of := false } } M') :
    wpS (.instr (.regular asz w (.bzhi dst src idx)) :: rest) Q E s M := by
  subst hn
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  intro st
  refine WrM.setReg hw hm s.status (fun y => .done ⟨{ y with status := { st with
      zf := bzhiV a ((s.regs.get idx).extractLsb' 0 8).toNat == 0,
      sf := (bzhiV a ((s.regs.get idx).extractLsb' 0 8).toNat).msb,
      cf := decide (w.bits ≤ ((s.regs.get idx).extractLsb' 0 8).toNat), of := false } }, Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
  exact Or.inl ⟨rfl, h st m' hm'⟩

/-- `pdep mask, src, dst`: the low bits of `src` deposited at the set bits of `mask`; the flags unchanged. -/
@[xrule] theorem wpS_pdep {asz w : Width} {dst src : Reg w} {mask : RegOrMem w} {b : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hb : RdM asz s M mask b) (hw : WrM asz s M (.reg dst) ((s.regs.get src).pdep b) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.pdep dst src mask)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine hb m hm _ _ _ ?_
  refine WrM.setReg hw hm s.status (fun y => .done ⟨y, Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
  exact Or.inl ⟨rfl, h m' hm'⟩

/-- `pext mask, src, dst`: the bits of `src` at the set bits of `mask`, packed low; the flags unchanged. -/
@[xrule] theorem wpS_pext {asz w : Width} {dst src : Reg w} {mask : RegOrMem w} {b : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hb : RdM asz s M mask b) (hw : WrM asz s M (.reg dst) ((s.regs.get src).pext b) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.pext dst src mask)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine hb m hm _ _ _ ?_
  refine WrM.setReg hw hm s.status (fun y => .done ⟨y, Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
  exact Or.inl ⟨rfl, h m' hm'⟩

/-- `mulx src, lo, hi`: the full product of `src` and `rdx`, its low half to `lo` and then its high half to
`hi` (the high half wins when they are the same register); the flags unchanged. -/
@[xrule] theorem wpS_mulx {asz w : Width} {hi lo : Reg w} {src : RegOrMem w} {a : w.type}
    {s₁ s₂ : MachineData} {M₁ M₂ : DataMem → Prop}
    (ha : RdM asz s M src a)
    (hw1 : WrM asz s M (.reg lo) (BitVec.ofInt w.bits (a.unsigned * (s.regs.get (.low .rdx w)).unsigned)) s₁ M₁)
    (hw2 : WrM asz s₁ M₁ (.reg hi)
      (BitVec.ofInt w.bits ((a.unsigned * (s.regs.get (.low .rdx w)).unsigned) >>> w.bits)) s₂ M₂)
    (h : wpS rest Q E { s₂ with status := s.status } M₂) :
    wpS (.instr (.regular asz w (.mulx hi lo src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  refine WrM.setReg hw1 hm s.status (fun x => .done ⟨x.setReg hi
      (BitVec.ofInt w.bits ((a.unsigned * (s.regs.get (.low .rdx w)).unsigned) >>> w.bits)),
      Host.addrOf (k+1)⟩) _ (fun m₁ hm₁ => ?_)
  refine WrM.setReg hw2 hm₁ s.status (fun y => .done ⟨y, Host.addrOf (k+1)⟩) _
    (fun m₂ hm₂ => Or.inl ⟨rfl, h m₂ hm₂⟩)

/-- `rorx $c, src, dst`: `src` rotated right by `c` masked to 5 bits (6 at 64 bits); the flags unchanged. -/
@[xrule] theorem wpS_rorx {asz w : Width} {dst : Reg w} {src : RegOrMem w} {c : Int64} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : (c.toBitVec.take 8).toNat &&& shiftMask w = n)
    (ha : RdM asz s M src a) (hw : WrM asz s M (.reg dst) (a.rotateRight n) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.rorx dst src (.int64 c))) :: rest) Q E s M := by
  subst hn
  -- the semantics masks the count by a `match` on the width of its own, which reduces once the width does
  cases w <;>
  · intro m hm; apply wp_one; intro k
    simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
    refine ha m hm _ _ _ ?_
    refine WrM.setReg hw hm s.status (fun y => .done ⟨y, Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
    exact Or.inl ⟨rfl, h m' hm'⟩

/-- `shlx cnt, src, dst`: `src` shifted left by `cnt` masked to 5 bits (6 at 64 bits); the flags
unchanged. -/
@[xrule] theorem wpS_shlx {asz w : Width} {dst cnt : Reg w} {src : RegOrMem w} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : (s.regs.get cnt).toNat &&& shiftMask w = n)
    (ha : RdM asz s M src a) (hw : WrM asz s M (.reg dst) (a <<< n) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.shlx dst src cnt)) :: rest) Q E s M := by
  subst hn
  -- the semantics masks the count by a `match` on the width of its own, which reduces once the width does
  cases w <;>
  · intro m hm; apply wp_one; intro k
    simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
    refine ha m hm _ _ _ ?_
    refine WrM.setReg hw hm s.status (fun y => .done ⟨y, Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
    exact Or.inl ⟨rfl, h m' hm'⟩

/-- `shrx cnt, src, dst`: `src` shifted right (logical) by `cnt` masked; the flags unchanged. -/
@[xrule] theorem wpS_shrx {asz w : Width} {dst cnt : Reg w} {src : RegOrMem w} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : (s.regs.get cnt).toNat &&& shiftMask w = n)
    (ha : RdM asz s M src a) (hw : WrM asz s M (.reg dst) (a.ushiftRight n) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.shrx dst src cnt)) :: rest) Q E s M := by
  subst hn
  -- the semantics masks the count by a `match` on the width of its own, which reduces once the width does
  cases w <;>
  · intro m hm; apply wp_one; intro k
    simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
    refine ha m hm _ _ _ ?_
    refine WrM.setReg hw hm s.status (fun y => .done ⟨y, Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
    exact Or.inl ⟨rfl, h m' hm'⟩

/-- `sarx cnt, src, dst`: `src` shifted right (arithmetic) by `cnt` masked; the flags unchanged. -/
@[xrule] theorem wpS_sarx {asz w : Width} {dst cnt : Reg w} {src : RegOrMem w} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : (s.regs.get cnt).toNat &&& shiftMask w = n)
    (ha : RdM asz s M src a) (hw : WrM asz s M (.reg dst) (a.sshiftRight n) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.sarx dst src cnt)) :: rest) Q E s M := by
  subst hn
  -- the semantics masks the count by a `match` on the width of its own, which reduces once the width does
  cases w <;>
  · intro m hm; apply wp_one; intro k
    simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
    refine ha m hm _ _ _ ?_
    refine WrM.setReg hw hm s.status (fun y => .done ⟨y, Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
    exact Or.inl ⟨rfl, h m' hm'⟩

/-! ## Bit counts -/

/-- `tzcnt src, dst`: the number of trailing zero bits; `cf` whether `src` is zero, `zf` whether the count is,
the other flags undefined. -/
@[xrule] theorem wpS_tzcnt {asz w : Width} {dst : Reg w} {src : RegOrMem w} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : RdM asz s M src a) (hw : WrM asz s M (.reg dst) a.ctz s' M')
    (h : ∀ st : StatusFlags, wpS rest Q E { s' with status := { st with cf := a == 0, zf := a.ctz == 0 } } M') :
    wpS (.instr (.regular asz w (.tzcnt dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  intro st
  refine WrM.setReg hw hm s.status (fun y => .done ⟨{ y with status := { st with cf := a == 0, zf := a.ctz == 0 } },
      Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
  exact Or.inl ⟨rfl, h st m' hm'⟩

/-- `lzcnt src, dst`: the number of leading zero bits; `cf` whether `src` is zero, `zf` whether the count is,
the other flags undefined. -/
@[xrule] theorem wpS_lzcnt {asz w : Width} {dst : Reg w} {src : RegOrMem w} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : RdM asz s M src a) (hw : WrM asz s M (.reg dst) a.clz s' M')
    (h : ∀ st : StatusFlags, wpS rest Q E { s' with status := { st with cf := a == 0, zf := a.clz == 0 } } M') :
    wpS (.instr (.regular asz w (.lzcnt dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  intro st
  refine WrM.setReg hw hm s.status (fun y => .done ⟨{ y with status := { st with cf := a == 0, zf := a.clz == 0 } },
      Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
  exact Or.inl ⟨rfl, h st m' hm'⟩

/-- `popcnt src, dst`: the number of set bits; `zf` whether `src` is zero, the other flags clear. -/
@[xrule] theorem wpS_popcnt {asz w : Width} {dst : Reg w} {src : RegOrMem w} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : RdM asz s M src a) (hw : WrM asz s M (.reg dst) a.cpop s' M')
    (h : wpS rest Q E { s' with status :=
      { cf := false, pf := false, af := false, zf := a == 0, sf := false, of := false } } M') :
    wpS (.instr (.regular asz w (.popcnt dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  refine WrM.setReg hw hm s.status (fun y => .done ⟨{ y with status :=
      { cf := false, pf := false, af := false, zf := a == 0, sf := false, of := false } }, Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
  exact Or.inl ⟨rfl, h m' hm'⟩

/-! ## Carry chains -/

/-- `adcx src, dst`: `dst := dst + src + cf`, the carry out in `cf`; the other flags unchanged. -/
@[xrule] theorem wpS_adcx {asz w : Width} {dst : Reg w} {src : RegOrMem w} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : RdM asz s M src a)
    (hw : WrM asz s M (.reg dst) (a + s.regs.get dst + BitVec.ofNat w.bits s.status.cf.toNat) s' M')
    (h : wpS rest Q E { s' with status := { s.status with
      cf := (a + s.regs.get dst + BitVec.ofNat w.bits s.status.cf.toNat).unsigned !=
        a.unsigned + (s.regs.get dst).unsigned + s.status.cf.toNat } } M') :
    wpS (.instr (.regular asz w (.adcx dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  refine WrM.setReg hw hm s.status (fun y => .done ⟨{ y with status := { s.status with
      cf := (a + s.regs.get dst + BitVec.ofNat w.bits s.status.cf.toNat).unsigned !=
        a.unsigned + (s.regs.get dst).unsigned + s.status.cf.toNat } }, Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
  exact Or.inl ⟨rfl, h m' hm'⟩

/-- `adox src, dst`: `dst := dst + src + of`, the carry out in `of`; the other flags unchanged. -/
@[xrule] theorem wpS_adox {asz w : Width} {dst : Reg w} {src : RegOrMem w} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : RdM asz s M src a)
    (hw : WrM asz s M (.reg dst) (a + s.regs.get dst + BitVec.ofNat w.bits s.status.of.toNat) s' M')
    (h : wpS rest Q E { s' with status := { s.status with
      of := (a + s.regs.get dst + BitVec.ofNat w.bits s.status.of.toNat).unsigned !=
        a.unsigned + (s.regs.get dst).unsigned + s.status.of.toNat } } M') :
    wpS (.instr (.regular asz w (.adox dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  refine WrM.setReg hw hm s.status (fun y => .done ⟨{ y with status := { s.status with
      of := (a + s.regs.get dst + BitVec.ofNat w.bits s.status.of.toNat).unsigned !=
        a.unsigned + (s.regs.get dst).unsigned + s.status.of.toNat } }, Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
  exact Or.inl ⟨rfl, h m' hm'⟩

/-! ## CRC32 -/

/-- `crc32 src, dst`: the CRC-32C of `src` continued from the low dword of `dst`, zero-extended into `dst`;
the flags unchanged. -/
@[xrule] theorem wpS_crc32 {asz w w' : Width} {dst : Reg w} {src : RegOrMem w'} {x : w'.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hx : RdM asz s M src x)
    (hw : WrM asz s M (.reg dst) ((crc32c ((s.regs.get dst).setWidth 32) x).setWidth w.bits) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.crc32 dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine hx m hm _ _ _ ?_
  refine WrM.setReg hw hm s.status (fun y => .done ⟨y, Host.addrOf (k+1)⟩) _ (fun m' hm' => ?_)
  exact Or.inl ⟨rfl, h m' hm'⟩

end X86WP
