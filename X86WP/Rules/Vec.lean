-- Graken's own file (Apache License 2.0; see NOTICE), not from Doppio: X86WP's rules for vector instructions.
module

public import X86WP.OperandAvx
public meta import X86WP.Attr
public import X86WP.Attr

open Kraken.X64

@[expose] public section

/-!
# Rules for vector instructions

The step rules of `xstep` for the SSE and VEX instructions of Kraken's syntax, in the style of X86WP's own
rules (`X86WP/Rules/Int.lean`): each takes the facts about its operands (`AvxRdM`, `AvxWrM`, `AvxVexWrM`,
which `X86WP/OperandAvx.lean` proves for registers and memory) and the continuation after the instruction.

An operation reads its operands and writes its destination in one of a few shapes (`wpS_sse`, ...): each
shape is a lemma about any `AvxOperation` whose meaning unfolds to it, and each instruction's rule is that
lemma at the instruction (its meaning unfolds by `rfl`). An immediate is a number (`.int64 c`), of which an
instruction reads the low byte. A module that steps through these instructions imports this one.
-/

namespace X86WP

open Kraken (Labels)

variable [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
  {s : MachineData} {M : DataMem → Prop}

/-! ## Shapes -/

/-- A legacy SSE operation `dst := f dst src` on operands of `v` bits: the source read with the alignment
check (a memory source must be 16-byte aligned), the destination read and written without it, every bit of
the register above `v` kept. -/
theorem wpS_sse {asz : Width} {w v : AvxWidth} {op : AvxOperation w} {dst : AvxDst v}
    {src : AvxRegOrMem v} {f : v.type → v.type → v.type} {a b : v.type} {s' : MachineData}
    {M' : DataMem → Prop}
    (hop : ∀ (L : Labels) (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects),
      @AvxOperation.interp L ⟨asz⟩ w op p s next =
        @AvxRegOrMem.interp v L ⟨asz⟩ src s p (fun b s =>
          @AvxRegOrMem.interp v L ⟨asz⟩ dst s p (fun a s =>
            @MachineData.setAvxLegacy v L ⟨asz⟩ s dst (f a b) p next false) false) true)
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (f a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w op) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, hop]
  refine hb m hm _ _ _ ?_
  refine ha m hm _ _ _ ?_
  exact hw m hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- A legacy SSE operation `dst := f src`: the source read with the alignment check, the destination
written. -/
theorem wpS_sse1 {asz : Width} {w v : AvxWidth} {op : AvxOperation w} {dst : AvxDst v}
    {src : AvxRegOrMem v} {f : v.type → v.type} {b : v.type} {s' : MachineData} {M' : DataMem → Prop}
    (hop : ∀ (L : Labels) (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects),
      @AvxOperation.interp L ⟨asz⟩ w op p s next =
        @AvxRegOrMem.interp v L ⟨asz⟩ src s p (fun b s =>
          @MachineData.setAvxLegacy v L ⟨asz⟩ s dst (f b) p next false) true)
    (hb : AvxRdM asz s M src true b) (hw : AvxWrM asz s M dst false (f b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w op) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, hop]
  refine hb m hm _ _ _ ?_
  exact hw m hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- A legacy SSE operation `dst := f dst src v0` that also reads xmm0 (`pblendvb`, `sha256rnds2`): `g` gives
what it reads of xmm0, from the vector registers alone. -/
theorem wpS_sse0 {asz : Width} {w v : AvxWidth} {op : AvxOperation w} {dst : AvxDst v}
    {src : AvxRegOrMem v} {g : RegZmms → v.type} {f : v.type → v.type → v.type → v.type} {a b : v.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hop : ∀ (L : Labels) (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects),
      @AvxOperation.interp L ⟨asz⟩ w op p s next =
        @AvxRegOrMem.interp v L ⟨asz⟩ src s p (fun b s =>
          @AvxRegOrMem.interp v L ⟨asz⟩ dst s p (fun a s =>
            @MachineData.setAvxLegacy v L ⟨asz⟩ s dst (f a b (g s.zmms)) p next false) false) true)
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (f a b (g s.zmms)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w op) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, hop]
  refine hb m hm _ _ _ ?_
  refine ha m hm _ _ _ ?_
  exact hw m hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- A legacy SSE operation `dst := f dst` (`pslldq`, `psrldq`): the destination read and written. -/
theorem wpS_sseD {asz : Width} {w v : AvxWidth} {op : AvxOperation w} {dst : AvxDst v}
    {f : v.type → v.type} {a : v.type} {s' : MachineData} {M' : DataMem → Prop}
    (hop : ∀ (L : Labels) (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects),
      @AvxOperation.interp L ⟨asz⟩ w op p s next =
        @AvxRegOrMem.interp v L ⟨asz⟩ dst s p (fun a s =>
          @MachineData.setAvxLegacy v L ⟨asz⟩ s dst (f a) p next false) false)
    (ha : AvxRdM asz s M dst false a) (hw : AvxWrM asz s M dst false (f a) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w op) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, hop]
  refine ha m hm _ _ _ ?_
  exact hw m hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- A legacy SSE move `dst := src`, with the alignment checks `al` (`movdqa`, `movaps`: both; `movdqu`,
`movups`: neither). -/
theorem wpS_sseMov {asz : Width} {w v : AvxWidth} {op : AvxOperation w} {dst : AvxDst v}
    {src : AvxRegOrMem v} {al : Bool} {b : v.type} {s' : MachineData} {M' : DataMem → Prop}
    (hop : ∀ (L : Labels) (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects),
      @AvxOperation.interp L ⟨asz⟩ w op p s next =
        @AvxRegOrMem.interp v L ⟨asz⟩ src s p (fun b s =>
          @MachineData.setAvxLegacy v L ⟨asz⟩ s dst b p next al) al)
    (hb : AvxRdM asz s M src al b) (hw : AvxWrM asz s M dst al b s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w op) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, hop]
  refine hb m hm _ _ _ ?_
  exact hw m hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- A legacy SSE shift by an immediate count `dst := f c dst`: `c` the low byte of the immediate. -/
theorem wpS_sseCntImm {asz : Width} {w v : AvxWidth} {op : AvxOperation w} {dst : AvxDst v}
    {c : Int64} {f : Nat → v.type → v.type} {a : v.type} {s' : MachineData} {M' : DataMem → Prop}
    (hop : ∀ (L : Labels) (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects),
      @AvxOperation.interp L ⟨asz⟩ w op p s next =
        @AvxShiftCount.interp L ⟨asz⟩ (.imm8 (.int64 c)) s p (fun n s =>
          @AvxRegOrMem.interp v L ⟨asz⟩ dst s p (fun a s =>
            @MachineData.setAvxLegacy v L ⟨asz⟩ s dst (f n a) p next false) false) true)
    (ha : AvxRdM asz s M dst false a) (hw : AvxWrM asz s M dst false (f (c.toBitVec.take 8).toNat a) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w op) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, hop, AvxShiftCount.interp, ConstExpr.interp!]
  refine ha m hm _ _ _ ?_
  exact hw m hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- A legacy SSE shift by the low quadword of an xmm register or of aligned memory, `dst := f c dst`. -/
theorem wpS_sseCnt {asz : Width} {w v : AvxWidth} {op : AvxOperation w} {dst : AvxDst v}
    {cnt : AvxRegOrMem .W128} {f : Nat → v.type → v.type} {a : v.type} {c : BitVec 128} {s' : MachineData}
    {M' : DataMem → Prop}
    (hop : ∀ (L : Labels) (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects),
      @AvxOperation.interp L ⟨asz⟩ w op p s next =
        @AvxShiftCount.interp L ⟨asz⟩ (.regOrMem cnt) s p (fun n s =>
          @AvxRegOrMem.interp v L ⟨asz⟩ dst s p (fun a s =>
            @MachineData.setAvxLegacy v L ⟨asz⟩ s dst (f n a) p next false) false) true)
    (hc : AvxRdM asz s M cnt true c) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (f (c.take 64).toNat a) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w op) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, hop, AvxShiftCount.interp]
  refine hc m hm _ _ _ ?_
  refine ha m hm _ _ _ ?_
  exact hw m hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-! ## Narrow sources

`pmovzx`, `pmovsx` and `vpbroadcast` read the low `k` bits of an xmm register or `k` bits of memory
(`AvxRegOrMem.interpPart`), zero-extended to 256 bits. -/

/-- Reading `k` bits of the xmm-or-memory operand `o` (`AvxRegOrMem.interpPart`) in `s`, with memory satisfying
`M`, gives `v` (the whole register, or the bits of memory, zero-extended to 256 bits) and leaves the state as it
is. -/
def AvxPartRdM (asz : Width) (s : MachineData) (M : DataMem → Prop) (o : AvxRegOrMem .W128) (k : Nat)
    (v : BitVec 256) : Prop :=
  ∀ m, M m → ∀ (p : Std.Rco Int64) (ret : BitVec 256 → MachineData → Effects) (post : MachineState → Prop),
    (ret v { s with dmem := m }).AllC post →
    (@AvxRegOrMem.interpPart _ ⟨asz⟩ o k { s with dmem := m } p ret).AllC post

namespace AvxPartRdM

@[xside] theorem xmm {asz : Width} {s : MachineData} {M : DataMem → Prop} {r : RegMm} {k : Nat} :
    AvxPartRdM asz s M (.avx (.xmm r)) k (((s.zmms.get512 r).setWidth 128).zeroExtend 256) := by
  intro m _ p ret post hk
  simp only [AvxRegOrMem.interpPart, RegZmms.get, AvxReg.base, AvxWidth.bits, take_eq_setWidth]
  exact hk

/-- `k` bits of memory, `k` the width of a general-purpose operand (8 to 64), zero-extended. -/
@[xside] theorem mem {s : MachineData} {M : DataMem → Prop} {a : AddrExpr} {ea : BitVec 64} {w : Width}
    {k : Nat} {v : w.type} (hk : k = w.bits) (ha : AddrEq s.regs a ea) (hM : MemRd M ea w v)
    (hr : RdOK ea w.bytes) :
    AvxPartRdM .W64 s M (.mem a) k (v.zeroExtend 256) := by
  subst hk
  intro m hm p ret post hkk
  have hea : (@AddrExpr.interp _ ⟨.W64⟩ a ({ s with dmem := m } : MachineData).regs p).zeroExtend 64
      = ea := ha p
  obtain ⟨i, hi, hv⟩ := hM m hm
  cases w <;>
  · simp only [AvxRegOrMem.interpPart, Width.bits, hea]
    unfold MachineData.load
    refine Kraken.Effects.AllC_require_read (by decide) hr ?_
    simp only [hi]
    rw [hv]; exact hkk

/-- 128 bits of memory, without the alignment check. -/
@[xside] theorem mem128 {s : MachineData} {M : DataMem → Prop} {a : AddrExpr} {ea : BitVec 64} {v : BitVec 128}
    (ha : AddrEq s.regs a ea) (hM : MemRdA M ea .W128 v) (hr : RdOK ea 16) :
    AvxPartRdM .W64 s M (.mem a) 128 (v.zeroExtend 256) := by
  intro m hm p ret post hkk
  have hea : (@AddrExpr.interp _ ⟨.W64⟩ a ({ s with dmem := m } : MachineData).regs p).zeroExtend 64
      = ea := ha p
  simp only [AvxRegOrMem.interpPart, hea]
  obtain ⟨i, hi, hv⟩ := hM m hm
  simp only [MachineData.loadAvx, Bool.false_and, Bool.false_eq_true, ite_false]
  refine Kraken.Effects.AllC_require_read (AvxWidth.bytes_lt _) hr ?_
  simp only [hi]
  rw [hv]; exact hkk

end AvxPartRdM

/-! ## Carry-less multiplication -/

/-- `pclmulqdq $c, src, dst`: within each 16-byte block, the carry-less product of the quadwords of `dst`
and `src` that bits 0 and 4 of `c` pick. -/
@[xrule] theorem wpS_pclmulqdq {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {c : Int64} {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (a.clmulQwords b (c.toBitVec.take 8)) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pclmulqdq dst src (.int64 c))) :: rest) Q E s M :=
  wpS_sse (f := fun a b => a.clmulQwords b (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb ha hw h

/-! ## AES -/

/-- `aesenc src, dst`: one round of the cipher on each 16-byte block, `dst` the state and `src` the round
key. -/
@[xrule] theorem wpS_aesenc {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.blocks Aes.encRound a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.aesenc dst src)) :: rest) Q E s M :=
  wpS_sse (f := BitVec.blocks Aes.encRound) (fun _ _ _ _ => rfl) hb ha hw h

/-- `aesenclast src, dst`: the last round of the cipher on each 16-byte block. -/
@[xrule] theorem wpS_aesenclast {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.blocks Aes.encLast a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.aesenclast dst src)) :: rest) Q E s M :=
  wpS_sse (f := BitVec.blocks Aes.encLast) (fun _ _ _ _ => rfl) hb ha hw h

/-- `aesdec src, dst`: one round of the equivalent inverse cipher on each 16-byte block. -/
@[xrule] theorem wpS_aesdec {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.blocks Aes.decRound a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.aesdec dst src)) :: rest) Q E s M :=
  wpS_sse (f := BitVec.blocks Aes.decRound) (fun _ _ _ _ => rfl) hb ha hw h

/-- `aesdeclast src, dst`: the last round of the equivalent inverse cipher on each 16-byte block. -/
@[xrule] theorem wpS_aesdeclast {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.blocks Aes.decLast a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.aesdeclast dst src)) :: rest) Q E s M :=
  wpS_sse (f := BitVec.blocks Aes.decLast) (fun _ _ _ _ => rfl) hb ha hw h

/-- `aesimc src, dst`: `InvMixColumns` of each 16-byte block of `src`. -/
@[xrule] theorem wpS_aesimc {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b)
    (hw : AvxWrM asz s M dst false (BitVec.blocks1 Aes.invMixColumns b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.aesimc dst src)) :: rest) Q E s M :=
  wpS_sse1 (f := BitVec.blocks1 Aes.invMixColumns) (fun _ _ _ _ => rfl) hb hw h

/-- `aeskeygenassist $c, src, dst`: `SubWord` and `RotWord` of dwords 1 and 3 of `src`, with the round
constant `c`. -/
@[xrule] theorem wpS_aeskeygenassist {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {c : Int64} {b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b)
    (hw : AvxWrM asz s M dst false (BitVec.blocks1 (Aes.keygenAssist · (c.toBitVec.take 8)) b) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.aeskeygenassist dst src (.int64 c))) :: rest) Q E s M :=
  wpS_sse1 (f := BitVec.blocks1 (Aes.keygenAssist · (c.toBitVec.take 8))) (fun _ _ _ _ => rfl) hb hw h

/-! ## SHA-1 -/

/-- `sha1rnds4 $c, src, dst`: four rounds, with the round function and constant of `c % 4`. -/
@[xrule] theorem wpS_sha1rnds4 {asz : Width} {w : AvxWidth} {dst : AvxDst .W128} {src : AvxRegOrMem .W128}
    {c : Int64} {a b : BitVec 128} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (Sha1.rnds4 a b (c.toBitVec.take 8)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.sha1rnds4 dst src (.int64 c))) :: rest) Q E s M :=
  wpS_sse (f := fun a b => Sha1.rnds4 a b (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb ha hw h

/-- `sha1nexte src, dst`. -/
@[xrule] theorem wpS_sha1nexte {asz : Width} {w : AvxWidth} {dst : AvxDst .W128} {src : AvxRegOrMem .W128}
    {a b : BitVec 128} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (Sha1.nexte a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.sha1nexte dst src)) :: rest) Q E s M :=
  wpS_sse (f := Sha1.nexte) (fun _ _ _ _ => rfl) hb ha hw h

/-- `sha1msg1 src, dst`. -/
@[xrule] theorem wpS_sha1msg1 {asz : Width} {w : AvxWidth} {dst : AvxDst .W128} {src : AvxRegOrMem .W128}
    {a b : BitVec 128} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (Sha1.msg1 a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.sha1msg1 dst src)) :: rest) Q E s M :=
  wpS_sse (f := Sha1.msg1) (fun _ _ _ _ => rfl) hb ha hw h

/-- `sha1msg2 src, dst`. -/
@[xrule] theorem wpS_sha1msg2 {asz : Width} {w : AvxWidth} {dst : AvxDst .W128} {src : AvxRegOrMem .W128}
    {a b : BitVec 128} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (Sha1.msg2 a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.sha1msg2 dst src)) :: rest) Q E s M :=
  wpS_sse (f := Sha1.msg2) (fun _ _ _ _ => rfl) hb ha hw h

/-! ## Galois field operations -/

/-- `gf2p8mulb src, dst`: each byte of `dst` times the same byte of `src` in GF(2^8). -/
@[xrule] theorem wpS_gf2p8mulb {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (a.gf2p8mul b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.gf2p8mulb dst src)) :: rest) Q E s M :=
  wpS_sse (f := BitVec.gf2p8mul) (fun _ _ _ _ => rfl) hb ha hw h

/-- `gf2p8affineqb $c, src, dst`: each byte of `dst` through the affine transformation of its quadword of
`src`, plus `c`. -/
@[xrule] theorem wpS_gf2p8affineqb {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {c : Int64} {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (a.gf2p8affine b (c.toBitVec.take 8) false) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.gf2p8affineqb dst src (.int64 c))) :: rest) Q E s M :=
  wpS_sse (f := fun a b => a.gf2p8affine b (c.toBitVec.take 8) false) (fun _ _ _ _ => rfl) hb ha hw h

/-- `gf2p8affineinvqb $c, src, dst`: as `gf2p8affineqb`, of each byte's inverse in GF(2^8). -/
@[xrule] theorem wpS_gf2p8affineinvqb {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {c : Int64} {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (a.gf2p8affine b (c.toBitVec.take 8) true) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.gf2p8affineinvqb dst src (.int64 c))) :: rest) Q E s M :=
  wpS_sse (f := fun a b => a.gf2p8affine b (c.toBitVec.take 8) true) (fun _ _ _ _ => rfl) hb ha hw h

/-! ## SSE2 to SSE4.2 integer operations -/

/-- `padd* src, dst`: lane-wise sums. -/
@[xrule] theorem wpS_padd {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (· + ·) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.padd n dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => BitVec.packedBinOp n.toLaneWidth (· + ·) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `psub* src, dst`: lane-wise differences `dst - src`. -/
@[xrule] theorem wpS_psub {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (· - ·) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.psub n dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => BitVec.packedBinOp n.toLaneWidth (· - ·) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `pmullw`, `pmulld`: the low halves of the lane-wise products. -/
@[xrule] theorem wpS_pmull {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (· * ·) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pmull n dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => BitVec.packedBinOp n.toLaneWidth (· * ·) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `pmulhw src, dst`: the high halves of the signed products of words. -/
@[xrule] theorem wpS_pmulhw {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.packedBinOp .W16 (fun x y => BitVec.ofInt 16 ((x.toInt * y.toInt) >>> 16)) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pmulhw dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => BitVec.packedBinOp .W16 (fun x y => BitVec.ofInt 16 ((x.toInt * y.toInt) >>> 16)) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `pmuludq src, dst`: the products of the low dwords of each quadword. -/
@[xrule] theorem wpS_pmuludq {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (a.mulEvenDwords b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pmuludq dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => a.mulEvenDwords b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `pcmpeq* src, dst`: all ones in each lane where `dst` and `src` are equal. -/
@[xrule] theorem wpS_pcmpeq {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (fun x y => if x == y then BitVec.allOnes _ else 0) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pcmpeq n dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => BitVec.packedBinOp n.toLaneWidth (fun x y => if x == y then BitVec.allOnes _ else 0) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `pcmpgt* src, dst`: all ones in each lane where `dst` is greater than `src` (signed). -/
@[xrule] theorem wpS_pcmpgt {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (fun x y => if y.slt x then BitVec.allOnes _ else 0) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pcmpgt n dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => BitVec.packedBinOp n.toLaneWidth (fun x y => if y.slt x then BitVec.allOnes _ else 0) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `pminu* src, dst`: lane-wise unsigned minima. -/
@[xrule] theorem wpS_pminu {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (fun x y => if x.ult y then x else y) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pminu n dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => BitVec.packedBinOp n.toLaneWidth (fun x y => if x.ult y then x else y) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `pmins* src, dst`: lane-wise signed minima. -/
@[xrule] theorem wpS_pmins {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (fun x y => if x.slt y then x else y) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pmins n dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => BitVec.packedBinOp n.toLaneWidth (fun x y => if x.slt y then x else y) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `pmaxu* src, dst`: lane-wise unsigned maxima. -/
@[xrule] theorem wpS_pmaxu {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (fun x y => if y.ult x then x else y) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pmaxu n dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => BitVec.packedBinOp n.toLaneWidth (fun x y => if y.ult x then x else y) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `pmaxs* src, dst`: lane-wise signed maxima. -/
@[xrule] theorem wpS_pmaxs {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (fun x y => if y.slt x then x else y) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pmaxs n dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => BitVec.packedBinOp n.toLaneWidth (fun x y => if y.slt x then x else y) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `packss* src, dst`: the lanes of `dst`, then of `src`, narrowed with signed saturation. -/
@[xrule] theorem wpS_packss {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.pack n.bits true a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.packss n dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => BitVec.pack n.bits true a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `packus* src, dst`: the lanes of `dst`, then of `src`, narrowed with unsigned saturation. -/
@[xrule] theorem wpS_packus {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.pack n.bits false a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.packus n dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => BitVec.pack n.bits false a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `pand src, dst`. -/
@[xrule] theorem wpS_pand {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (a &&& b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pand dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => a &&& b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `pandn src, dst`: `~dst & src`. -/
@[xrule] theorem wpS_pandn {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (~~~a &&& b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pandn dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => ~~~a &&& b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `por src, dst`. -/
@[xrule] theorem wpS_por {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (a ||| b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.por dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => a ||| b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `pxor src, dst`. -/
@[xrule] theorem wpS_pxor {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (a ^^^ b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pxor dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => a ^^^ b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `pshufb src, dst`: the bytes of `dst` that the bytes of `src` pick, within each 16-byte block. -/
@[xrule] theorem wpS_pshufb {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (a.shuffleBytes b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pshufb dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => a.shuffleBytes b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `punpckl* src, dst`: the low lanes of each block of `dst` and `src` interleaved. -/
@[xrule] theorem wpS_punpckl {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.unpack n.bits (high := false) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.punpckl n dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => BitVec.unpack n.bits (high := false) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `punpckh* src, dst`: the high lanes of each block of `dst` and `src` interleaved. -/
@[xrule] theorem wpS_punpckh {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (BitVec.unpack n.bits (high := true) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.punpckh n dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => BitVec.unpack n.bits (high := true) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `palignr $c, src, dst`: within each block, `dst` above `src` shifted right by `c` bytes. -/
@[xrule] theorem wpS_palignr {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (a.alignBytes b (c.toBitVec.take 8)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.palignr dst src (.int64 c))) :: rest) Q E s M :=
  wpS_sse (f := fun a b => a.alignBytes b (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb ha hw h

/-- `pblendw $c, src, dst`: words from `src` where the bits of `c` are set. -/
@[xrule] theorem wpS_pblendw {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (a.blendWords b (c.toBitVec.take 8)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pblendw dst src (.int64 c))) :: rest) Q E s M :=
  wpS_sse (f := fun a b => a.blendWords b (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb ha hw h

/-- `pshufd $c, src, dst`: the dwords of `src` that `c` picks, within each block. -/
@[xrule] theorem wpS_pshufd {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src : AvxRegOrMem w}
    {b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (hw : AvxWrM asz s M dst false (b.shuffleDwords (c.toBitVec.take 8)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pshufd dst src (.int64 c))) :: rest) Q E s M :=
  wpS_sse1 (f := fun b => b.shuffleDwords (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb hw h

/-- `pshufhw $c, src, dst`: the high words of each block of `src` shuffled by `c`. -/
@[xrule] theorem wpS_pshufhw {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src : AvxRegOrMem w}
    {b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (hw : AvxWrM asz s M dst false (b.shuffleHighWords (c.toBitVec.take 8)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pshufhw dst src (.int64 c))) :: rest) Q E s M :=
  wpS_sse1 (f := fun b => b.shuffleHighWords (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb hw h

/-- `pshuflw $c, src, dst`: the low words of each block of `src` shuffled by `c`. -/
@[xrule] theorem wpS_pshuflw {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src : AvxRegOrMem w}
    {b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (hw : AvxWrM asz s M dst false (b.shuffleLowWords (c.toBitVec.take 8)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pshuflw dst src (.int64 c))) :: rest) Q E s M :=
  wpS_sse1 (f := fun b => b.shuffleLowWords (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb hw h

/-- `psll* $c, dst`: each lane shifted left (zero from the lane width up), by the low byte of `c`. -/
@[xrule] theorem wpS_psll_imm {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {c : Int64} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false ((fun (c : Nat) (a : w.type) => a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x <<< c else 0)) (c.toBitVec.take 8).toNat a) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.psll n dst (.imm8 (.int64 c)))) :: rest) Q E s M :=
  wpS_sseCntImm (f := fun c a => a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x <<< c else 0)) (fun _ _ _ _ => rfl) ha hw h

/-- `psll* cnt, dst`: each lane shifted left (zero from the lane width up), by the low quadword of `cnt` (an xmm register or aligned memory). -/
@[xrule] theorem wpS_psll {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {cnt : AvxRegOrMem .W128}
    {a : w.type} {x : BitVec 128} {s' : MachineData} {M' : DataMem → Prop}
    (hc : AvxRdM asz s M cnt true x) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false ((fun (c : Nat) (a : w.type) => a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x <<< c else 0)) (x.take 64).toNat a) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.psll n dst (.regOrMem cnt))) :: rest) Q E s M :=
  wpS_sseCnt (f := fun c a => a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x <<< c else 0)) (fun _ _ _ _ => rfl) hc ha hw h

/-- `psrl* $c, dst`: each lane shifted right, logical, by the low byte of `c`. -/
@[xrule] theorem wpS_psrl_imm {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {c : Int64} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false ((fun (c : Nat) (a : w.type) => a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x >>> c else 0)) (c.toBitVec.take 8).toNat a) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.psrl n dst (.imm8 (.int64 c)))) :: rest) Q E s M :=
  wpS_sseCntImm (f := fun c a => a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x >>> c else 0)) (fun _ _ _ _ => rfl) ha hw h

/-- `psrl* cnt, dst`: each lane shifted right, logical, by the low quadword of `cnt` (an xmm register or aligned memory). -/
@[xrule] theorem wpS_psrl {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {cnt : AvxRegOrMem .W128}
    {a : w.type} {x : BitVec 128} {s' : MachineData} {M' : DataMem → Prop}
    (hc : AvxRdM asz s M cnt true x) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false ((fun (c : Nat) (a : w.type) => a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x >>> c else 0)) (x.take 64).toNat a) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.psrl n dst (.regOrMem cnt))) :: rest) Q E s M :=
  wpS_sseCnt (f := fun c a => a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x >>> c else 0)) (fun _ _ _ _ => rfl) hc ha hw h

/-- `psra* $c, dst`: each lane shifted right, arithmetic, by the low byte of `c`. -/
@[xrule] theorem wpS_psra_imm {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {c : Int64} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false ((fun (c : Nat) (a : w.type) => a.mapLanes n.toLaneWidth (·.sshiftRight c)) (c.toBitVec.take 8).toNat a) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.psra n dst (.imm8 (.int64 c)))) :: rest) Q E s M :=
  wpS_sseCntImm (f := fun c a => a.mapLanes n.toLaneWidth (·.sshiftRight c)) (fun _ _ _ _ => rfl) ha hw h

/-- `psra* cnt, dst`: each lane shifted right, arithmetic, by the low quadword of `cnt` (an xmm register or aligned memory). -/
@[xrule] theorem wpS_psra {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {cnt : AvxRegOrMem .W128}
    {a : w.type} {x : BitVec 128} {s' : MachineData} {M' : DataMem → Prop}
    (hc : AvxRdM asz s M cnt true x) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false ((fun (c : Nat) (a : w.type) => a.mapLanes n.toLaneWidth (·.sshiftRight c)) (x.take 64).toNat a) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.psra n dst (.regOrMem cnt))) :: rest) Q E s M :=
  wpS_sseCnt (f := fun c a => a.mapLanes n.toLaneWidth (·.sshiftRight c)) (fun _ _ _ _ => rfl) hc ha hw h

/-- `pslldq $c, dst`: each 16-byte block shifted left by the low byte of `c` bytes. -/
@[xrule] theorem wpS_pslldq {asz : Width} {w : AvxWidth} {dst : AvxDst w} {c : Int64} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : AvxRdM asz s M dst false a) (hw : AvxWrM asz s M dst false (a.byteShiftLeft (c.toBitVec.take 8).toNat) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pslldq dst (.int64 c))) :: rest) Q E s M :=
  wpS_sseD (f := fun a => a.byteShiftLeft (c.toBitVec.take 8).toNat) (fun _ _ _ _ => rfl) ha hw h

/-- `psrldq $c, dst`: each 16-byte block shifted right by the low byte of `c` bytes. -/
@[xrule] theorem wpS_psrldq {asz : Width} {w : AvxWidth} {dst : AvxDst w} {c : Int64} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : AvxRdM asz s M dst false a) (hw : AvxWrM asz s M dst false (a.byteShiftRight (c.toBitVec.take 8).toNat) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.psrldq dst (.int64 c))) :: rest) Q E s M :=
  wpS_sseD (f := fun a => a.byteShiftRight (c.toBitVec.take 8).toNat) (fun _ _ _ _ => rfl) ha hw h

/-- `pblendvb src, dst`: bytes from `src` where the top bit of the same byte of xmm0 is set. -/
@[xrule] theorem wpS_pblendvb {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (a.blendBytes b ((s.zmms.get512 .mm0).setWidth _)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pblendvb dst src)) :: rest) Q E s M :=
  wpS_sse0 (g := fun z => (z.get512 .mm0).setWidth _) (f := fun a b x => a.blendBytes b x)
    (fun _ _ _ _ => rfl) hb ha hw h

/-- `sha256rnds2 src, dst`: two rounds of SHA-256, with the message words and constants in xmm0. -/
@[xrule] theorem wpS_sha256rnds2 {asz : Width} {w : AvxWidth} {dst : AvxDst .W128} {src : AvxRegOrMem .W128}
    {a b : BitVec 128} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (Sha256.rounds2 a b (s.zmms.get (.xmm .mm0))) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.sha256rnds2 dst src)) :: rest) Q E s M :=
  wpS_sse0 (g := fun z => z.get (.xmm .mm0)) (f := fun a b x => Sha256.rounds2 a b x) (fun _ _ _ _ => rfl) hb ha hw h

/-- `sha256msg1 src, dst`. -/
@[xrule] theorem wpS_sha256msg1 {asz : Width} {w : AvxWidth} {dst : AvxDst .W128} {src : AvxRegOrMem .W128}
    {a b : BitVec 128} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (Sha256.msg1 a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.sha256msg1 dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => Sha256.msg1 a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `sha256msg2 src, dst`. -/
@[xrule] theorem wpS_sha256msg2 {asz : Width} {w : AvxWidth} {dst : AvxDst .W128} {src : AvxRegOrMem .W128}
    {a b : BitVec 128} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (ha : AvxRdM asz s M dst false a)
    (hw : AvxWrM asz s M dst false (Sha256.msg2 a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.sha256msg2 dst src)) :: rest) Q E s M :=
  wpS_sse (f := fun a b => Sha256.msg2 a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `movdqu src, dst` (unaligned): the bits above 128 of a register destination kept. -/
@[xrule] theorem wpS_movdqu {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w} {b : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src false b) (hw : AvxWrM asz s M dst false b s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.movdqu dst src)) :: rest) Q E s M :=
  wpS_sseMov (al := false) (fun _ _ _ _ => rfl) hb hw h

/-- `movdqa src, dst` (aligned): the bits above 128 of a register destination kept. -/
@[xrule] theorem wpS_movdqa {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w} {b : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (hw : AvxWrM asz s M dst true b s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.movdqa dst src)) :: rest) Q E s M :=
  wpS_sseMov (al := true) (fun _ _ _ _ => rfl) hb hw h

/-- `movups src, dst` (unaligned): the bits above 128 of a register destination kept. -/
@[xrule] theorem wpS_movups {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w} {b : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src false b) (hw : AvxWrM asz s M dst false b s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.movups dst src)) :: rest) Q E s M :=
  wpS_sseMov (al := false) (fun _ _ _ _ => rfl) hb hw h

/-- `movaps src, dst` (aligned): the bits above 128 of a register destination kept. -/
@[xrule] theorem wpS_movaps {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w} {b : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (hw : AvxWrM asz s M dst true b s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.movaps dst src)) :: rest) Q E s M :=
  wpS_sseMov (al := true) (fun _ _ _ _ => rfl) hb hw h

/-- `pmovzx* src, dst`: the low lanes of `n` bits of `src` zero-extended to `m` bits. -/
@[xrule] theorem wpS_pmovzx {asz : Width} {w : AvxWidth} {n m : Width} {dst : AvxDst w} {src : AvxRegOrMem .W128}
    {b : BitVec 256} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxPartRdM asz s M src (w.bits / m.bits * n.bits) b)
    (hw : AvxWrM asz s M dst false (BitVec.extendLanes w.bits n.bits m.bits false b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pmovzx n m dst src)) :: rest) Q E s M := by
  intro m0 hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  refine hb m0 hm _ _ _ ?_
  exact hw m0 hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- `pmovsx* src, dst`: the low lanes of `n` bits of `src` sign-extended to `m` bits. -/
@[xrule] theorem wpS_pmovsx {asz : Width} {w : AvxWidth} {n m : Width} {dst : AvxDst w} {src : AvxRegOrMem .W128}
    {b : BitVec 256} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxPartRdM asz s M src (w.bits / m.bits * n.bits) b)
    (hw : AvxWrM asz s M dst false (BitVec.extendLanes w.bits n.bits m.bits true b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.pmovsx n m dst src)) :: rest) Q E s M := by
  intro m0 hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  refine hb m0 hm _ _ _ ?_
  exact hw m0 hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- `ptest b, a`: `zf` whether `a & b` is zero, `cf` whether `~a & b` is, the other flags clear. -/
@[xrule] theorem wpS_ptest {asz : Width} {w : AvxWidth} {a b : AvxRegOrMem w} {x y : w.type}
    (hy : AvxRdM asz s M b true y) (hx : AvxRdM asz s M a false x)
    (h : wpS rest Q E { s with status :=
      { cf := (~~~x &&& y) == 0, pf := false, af := false, zf := (x &&& y) == 0, sf := false, of := false } } M) :
    wpS (.instr (.avx asz w (.ptest a b)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  refine hy m hm _ _ _ ?_
  refine hx m hm _ _ _ ?_
  simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m hm⟩

/-- `pextr* $c, src, dst`: lane `c` (modulo the lanes of an xmm register) of `n` bits of `src`, zero-extended
into `dst`. -/
@[xrule] theorem wpS_pextr {asz : Width} {w : AvxWidth} {n w' : Width} {dst : Dst w'} {src : AvxReg w}
    {c : Int64} {s' : MachineData} {M' : DataMem → Prop}
    (hw : WrM asz s M dst (((s.zmms.get src).lane n.bits ((c.toBitVec.take 8).toNat % (128 / n.bits))).zeroExtend
      w'.bits) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.avx asz w (.pextr n dst src (.int64 c))) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  exact hw m hm s.status _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- `pinsr* $c, src, %xmm`: lane `c` of `n` bits of the register replaced by the low `n` bits of `src`; the
bits above 128 kept. -/
@[xrule] theorem wpS_pinsr {asz : Width} {n w' : Width} {r : RegMm} {src : RegOrMem w'} {c : Int64} {v : w'.type}
    (hv : RdM asz s M src v)
    (h : wpS rest Q E (setLow s r (((s.zmms.get512 r).take 128).insertLane n.bits
      ((c.toBitVec.take 8).toNat % (128 / n.bits)) (v.take n.bits))) M) :
    wpS (.instr (.avx asz .W128 (.pinsr n (.xmm r) src (.int64 c))) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  refine hv m hm _ _ _ ?_
  simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m hm⟩

/-- `movd`/`movq src, %xmm` from a general-purpose register or memory: the value zero-extended to 128
bits, the bits above kept. -/
@[xrule] theorem wpS_movIn {asz : Width} {n : Width} {r : RegMm} {src : RegOrMem n} {v : n.type}
    (hv : RdM asz s M src v) (h : wpS rest Q E (setLow s r (v.zeroExtend 128)) M) :
    wpS (.instr (.avx asz .W128 (.movIn n (.xmm r) src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  refine hv m hm _ _ _ ?_
  simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m hm⟩

/-- `movd`/`movq %xmm, dst` to a general-purpose register or memory: the low `n` bits. -/
@[xrule] theorem wpS_movOut {asz : Width} {w : AvxWidth} {n : Width} {dst : Dst n} {src : AvxReg w}
    {s' : MachineData} {M' : DataMem → Prop}
    (hw : WrM asz s M dst ((s.zmms.get src).take n.bits) s' M') (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.avx asz w (.movOut n dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  exact hw m hm s.status _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- `movq %xmm, %xmm`: the low quadword, zero-extended to 128 bits, the bits above kept. -/
@[xrule] theorem wpS_movq {asz : Width} {r q : RegMm} :
    wpS rest Q E (setLow s r (((s.zmms.get512 q).take 128 |>.take 64).zeroExtend 128)) M →
    wpS (.instr (.avx asz .W128 (.movq (.xmm r) (.xmm q))) :: rest) Q E s M := by
  intro h m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  exact Or.inl ⟨rfl, h m hm⟩

/-! ## VEX

The VEX forms read their sources without the alignment check and clear every bit of the destination
register above the operation width (`AvxVexWrM`). The first source (`SRC1`, VEX.vvvv) is a register; the
second (`SRC2`) a register or memory. -/

/-- A VEX operation `dst := f src1 src2`, the sources of `v` bits (the second of `u` bits, for
`vinserti128`): the second source read, then the first, then the destination written. -/
theorem wpS_vex {asz : Width} {w v u : AvxWidth} {op : AvxOperation w} {dst : AvxDst v}
    {src1 : AvxRegOrMem v} {src2 : AvxRegOrMem u} {f : v.type → u.type → v.type} {a : v.type} {b : u.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hop : ∀ (L : Labels) (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects),
      @AvxOperation.interp L ⟨asz⟩ w op p s next =
        @AvxRegOrMem.interp u L ⟨asz⟩ src2 s p (fun b s =>
          @AvxRegOrMem.interp v L ⟨asz⟩ src1 s p (fun a s =>
            @MachineData.setAvx v L ⟨asz⟩ s dst (f a b) p next false) false) false)
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (f a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w op) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, hop]
  refine hb m hm _ _ _ ?_
  refine ha m hm _ _ _ ?_
  exact hw m hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- A VEX operation `dst := f src1 src2 x`, `x` read from the vector registers by `g` (`vpblendvb`'s
mask). -/
theorem wpS_vex0 {asz : Width} {w v : AvxWidth} {op : AvxOperation w} {dst : AvxDst v}
    {src1 src2 : AvxRegOrMem v} {g : RegZmms → v.type} {f : v.type → v.type → v.type → v.type} {a b : v.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hop : ∀ (L : Labels) (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects),
      @AvxOperation.interp L ⟨asz⟩ w op p s next =
        @AvxRegOrMem.interp v L ⟨asz⟩ src2 s p (fun b s =>
          @AvxRegOrMem.interp v L ⟨asz⟩ src1 s p (fun a s =>
            @MachineData.setAvx v L ⟨asz⟩ s dst (f a b (g s.zmms)) p next false) false) false)
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (f a b (g s.zmms)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w op) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, hop]
  refine hb m hm _ _ _ ?_
  refine ha m hm _ _ _ ?_
  exact hw m hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- A VEX operation `dst := f src`, with the alignment checks `al` (`vmovdqa`, `vmovaps`: both; every other
one: neither). -/
theorem wpS_vex1 {asz : Width} {w v : AvxWidth} {op : AvxOperation w} {dst : AvxDst v}
    {src : AvxRegOrMem v} {al : Bool} {f : v.type → v.type} {b : v.type} {s' : MachineData}
    {M' : DataMem → Prop}
    (hop : ∀ (L : Labels) (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects),
      @AvxOperation.interp L ⟨asz⟩ w op p s next =
        @AvxRegOrMem.interp v L ⟨asz⟩ src s p (fun b s =>
          @MachineData.setAvx v L ⟨asz⟩ s dst (f b) p next al) al)
    (hb : AvxRdM asz s M src al b) (hw : AvxVexWrM asz s M dst al (f b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w op) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, hop]
  refine hb m hm _ _ _ ?_
  exact hw m hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- A VEX shift by an immediate count `dst := f c src`: `c` the low byte of the immediate. -/
theorem wpS_vexCntImm {asz : Width} {w v : AvxWidth} {op : AvxOperation w} {dst : AvxDst v}
    {src : AvxRegOrMem v} {c : Int64} {f : Nat → v.type → v.type} {a : v.type} {s' : MachineData}
    {M' : DataMem → Prop}
    (hop : ∀ (L : Labels) (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects),
      @AvxOperation.interp L ⟨asz⟩ w op p s next =
        @AvxShiftCount.interp L ⟨asz⟩ (.imm8 (.int64 c)) s p (fun n s =>
          @AvxRegOrMem.interp v L ⟨asz⟩ src s p (fun a s =>
            @MachineData.setAvx v L ⟨asz⟩ s dst (f n a) p next false) false) false)
    (ha : AvxRdM asz s M src false a) (hw : AvxVexWrM asz s M dst false (f (c.toBitVec.take 8).toNat a) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w op) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, hop, AvxShiftCount.interp, ConstExpr.interp!]
  refine ha m hm _ _ _ ?_
  exact hw m hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- A VEX shift by the low quadword of an xmm register or of memory, `dst := f c src`. -/
theorem wpS_vexCnt {asz : Width} {w v : AvxWidth} {op : AvxOperation w} {dst : AvxDst v}
    {src : AvxRegOrMem v} {cnt : AvxRegOrMem .W128} {f : Nat → v.type → v.type} {a : v.type} {c : BitVec 128}
    {s' : MachineData} {M' : DataMem → Prop}
    (hop : ∀ (L : Labels) (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects),
      @AvxOperation.interp L ⟨asz⟩ w op p s next =
        @AvxShiftCount.interp L ⟨asz⟩ (.regOrMem cnt) s p (fun n s =>
          @AvxRegOrMem.interp v L ⟨asz⟩ src s p (fun a s =>
            @MachineData.setAvx v L ⟨asz⟩ s dst (f n a) p next false) false) false)
    (hc : AvxRdM asz s M cnt false c) (ha : AvxRdM asz s M src false a)
    (hw : AvxVexWrM asz s M dst false (f (c.take 64).toNat a) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w op) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, hop, AvxShiftCount.interp]
  refine hc m hm _ _ _ ?_
  refine ha m hm _ _ _ ?_
  exact hw m hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- `vpadd* src2, src1, dst`: lane-wise sums. -/
@[xrule] theorem wpS_vpadd {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (· + ·) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpadd n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.packedBinOp n.toLaneWidth (· + ·) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpsub* src2, src1, dst`: lane-wise differences `src1 - src2`. -/
@[xrule] theorem wpS_vpsub {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (· - ·) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpsub n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.packedBinOp n.toLaneWidth (· - ·) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpmullw`, `vpmulld`: the low halves of the lane-wise products. -/
@[xrule] theorem wpS_vpmull {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (· * ·) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpmull n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.packedBinOp n.toLaneWidth (· * ·) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpmulhw src2, src1, dst`: the high halves of the signed products of words. -/
@[xrule] theorem wpS_vpmulhw {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.packedBinOp .W16 (fun x y => BitVec.ofInt 16 ((x.toInt * y.toInt) >>> 16)) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpmulhw dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.packedBinOp .W16 (fun x y => BitVec.ofInt 16 ((x.toInt * y.toInt) >>> 16)) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpmuludq src2, src1, dst`: the products of the low dwords of each quadword. -/
@[xrule] theorem wpS_vpmuludq {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (a.mulEvenDwords b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpmuludq dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => a.mulEvenDwords b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpcmpeq* src2, src1, dst`: all ones in each lane where the sources are equal. -/
@[xrule] theorem wpS_vpcmpeq {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (fun x y => if x == y then BitVec.allOnes _ else 0) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpcmpeq n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.packedBinOp n.toLaneWidth (fun x y => if x == y then BitVec.allOnes _ else 0) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpcmpgt* src2, src1, dst`: all ones in each lane where `src1` is greater than `src2` (signed). -/
@[xrule] theorem wpS_vpcmpgt {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (fun x y => if y.slt x then BitVec.allOnes _ else 0) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpcmpgt n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.packedBinOp n.toLaneWidth (fun x y => if y.slt x then BitVec.allOnes _ else 0) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpminu* src2, src1, dst`: lane-wise unsigned minima. -/
@[xrule] theorem wpS_vpminu {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (fun x y => if x.ult y then x else y) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpminu n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.packedBinOp n.toLaneWidth (fun x y => if x.ult y then x else y) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpmins* src2, src1, dst`: lane-wise signed minima. -/
@[xrule] theorem wpS_vpmins {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (fun x y => if x.slt y then x else y) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpmins n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.packedBinOp n.toLaneWidth (fun x y => if x.slt y then x else y) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpmaxu* src2, src1, dst`: lane-wise unsigned maxima. -/
@[xrule] theorem wpS_vpmaxu {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (fun x y => if y.ult x then x else y) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpmaxu n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.packedBinOp n.toLaneWidth (fun x y => if y.ult x then x else y) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpmaxs* src2, src1, dst`: lane-wise signed maxima. -/
@[xrule] theorem wpS_vpmaxs {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.packedBinOp n.toLaneWidth (fun x y => if y.slt x then x else y) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpmaxs n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.packedBinOp n.toLaneWidth (fun x y => if y.slt x then x else y) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpackss* src2, src1, dst`: within each block, the lanes of `src1`, then of `src2`, narrowed with signed saturation. -/
@[xrule] theorem wpS_vpackss {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.pack n.bits true a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpackss n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.pack n.bits true a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpackus* src2, src1, dst`: as `vpackss*`, with unsigned saturation. -/
@[xrule] theorem wpS_vpackus {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.pack n.bits false a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpackus n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.pack n.bits false a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpand src2, src1, dst`. -/
@[xrule] theorem wpS_vpand {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (a &&& b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpand dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => a &&& b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpandn src2, src1, dst`: `~src1 & src2`. -/
@[xrule] theorem wpS_vpandn {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (~~~a &&& b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpandn dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => ~~~a &&& b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpor src2, src1, dst`. -/
@[xrule] theorem wpS_vpor {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (a ||| b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpor dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => a ||| b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpxor src2, src1, dst`. -/
@[xrule] theorem wpS_vpxor {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (a ^^^ b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpxor dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => a ^^^ b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpshufb src2, src1, dst`: the bytes of `src1` that the bytes of `src2` pick, within each 16-byte block. -/
@[xrule] theorem wpS_vpshufb {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (a.shuffleBytes b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpshufb dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => a.shuffleBytes b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpunpckl* src2, src1, dst`: the low lanes of each block of the sources interleaved. -/
@[xrule] theorem wpS_vpunpckl {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.unpack n.bits (high := false) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpunpckl n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.unpack n.bits (high := false) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpunpckh* src2, src1, dst`: the high lanes of each block of the sources interleaved. -/
@[xrule] theorem wpS_vpunpckh {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.unpack n.bits (high := true) a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpunpckh n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.unpack n.bits (high := true) a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpalignr $c, src2, src1, dst`: within each block, `src1` above `src2` shifted right by `c` bytes. -/
@[xrule] theorem wpS_vpalignr {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (a.alignBytes b (c.toBitVec.take 8)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpalignr dst src1 src2 (.int64 c))) :: rest) Q E s M :=
  wpS_vex (f := fun a b => a.alignBytes b (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpblendw $c, src2, src1, dst`: words from `src2` where the bits of `c` are set. -/
@[xrule] theorem wpS_vpblendw {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (a.blendWords b (c.toBitVec.take 8)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpblendw dst src1 src2 (.int64 c))) :: rest) Q E s M :=
  wpS_vex (f := fun a b => a.blendWords b (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpblendd $c, src2, src1, dst`: dwords from `src2` where the bits of `c` are set. -/
@[xrule] theorem wpS_vpblendd {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (a.blendDwords b (c.toBitVec.take 8)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpblendd dst src1 src2 (.int64 c))) :: rest) Q E s M :=
  wpS_vex (f := fun a b => a.blendDwords b (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vperm2i128 $c, src2, src1, dst`: each 128-bit half of `dst` one of the halves of the sources, or zero, as `c` picks. -/
@[xrule] theorem wpS_vperm2i128 {asz : Width} {c : Int64} {dst : AvxDst .W256} {src1 src2 : AvxRegOrMem .W256}
    {a b : BitVec 256} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (a.permute2Halves b (c.toBitVec.take 8)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz .W256 (.vperm2i128 dst src1 src2 (.int64 c))) :: rest) Q E s M :=
  wpS_vex (f := fun a b => a.permute2Halves b (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vshufps $c, src2, src1, dst`: within each block, two dwords of `src1` and two of `src2` that `c` picks. -/
@[xrule] theorem wpS_vshufps {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (a.shuffleDwordPairs b (c.toBitVec.take 8)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vshufps dst src1 src2 (.int64 c))) :: rest) Q E s M :=
  wpS_vex (f := fun a b => a.shuffleDwordPairs b (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vaesenc src2, src1, dst`: one round of the cipher on each 16-byte block, `src2` the round keys. -/
@[xrule] theorem wpS_vaesenc {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.blocks Aes.encRound a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vaesenc dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.blocks Aes.encRound a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vaesenclast src2, src1, dst`: the last round of the cipher on each 16-byte block. -/
@[xrule] theorem wpS_vaesenclast {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.blocks Aes.encLast a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vaesenclast dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.blocks Aes.encLast a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vaesdec src2, src1, dst`: one round of the equivalent inverse cipher on each 16-byte block. -/
@[xrule] theorem wpS_vaesdec {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.blocks Aes.decRound a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vaesdec dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.blocks Aes.decRound a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vaesdeclast src2, src1, dst`: the last round of the equivalent inverse cipher on each 16-byte block. -/
@[xrule] theorem wpS_vaesdeclast {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.blocks Aes.decLast a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vaesdeclast dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.blocks Aes.decLast a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpclmulqdq $c, src2, src1, dst`: within each 16-byte block, the carry-less product of the quadwords of the sources that bits 0 and 4 of `c` pick. -/
@[xrule] theorem wpS_vpclmulqdq {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (a.clmulQwords b (c.toBitVec.take 8)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpclmulqdq dst src1 src2 (.int64 c))) :: rest) Q E s M :=
  wpS_vex (f := fun a b => a.clmulQwords b (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vgf2p8mulb src2, src1, dst`: the bytes of the sources multiplied in GF(2^8). -/
@[xrule] theorem wpS_vgf2p8mulb {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (a.gf2p8mul b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vgf2p8mulb dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => a.gf2p8mul b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vgf2p8affineqb $c, src2, src1, dst`: each byte of `src1` through the affine transformation of its quadword of `src2`, plus `c`. -/
@[xrule] theorem wpS_vgf2p8affineqb {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (a.gf2p8affine b (c.toBitVec.take 8) false) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vgf2p8affineqb dst src1 src2 (.int64 c))) :: rest) Q E s M :=
  wpS_vex (f := fun a b => a.gf2p8affine b (c.toBitVec.take 8) false) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vgf2p8affineinvqb $c, src2, src1, dst`: as `vgf2p8affineqb`, of each byte's inverse in GF(2^8). -/
@[xrule] theorem wpS_vgf2p8affineinvqb {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (a.gf2p8affine b (c.toBitVec.take 8) true) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vgf2p8affineinvqb dst src1 src2 (.int64 c))) :: rest) Q E s M :=
  wpS_vex (f := fun a b => a.gf2p8affine b (c.toBitVec.take 8) true) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpermd src2, src1, dst`: the lanes of `src2` that the lanes of `src1` pick, across the whole vector. -/
@[xrule] theorem wpS_vperm {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.permuteLanes n.bits a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vperm n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.permuteLanes n.bits a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpsllv* src2, src1, dst`: each lane of `src1` shifted left by the same lane of `src2` (zero from the lane width up). -/
@[xrule] theorem wpS_vpsllv {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.shiftLanesBy n.bits 0 a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpsllv n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.shiftLanesBy n.bits 0 a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpsrlv* src2, src1, dst`: each lane of `src1` shifted right, logical, by the same lane of `src2`. -/
@[xrule] theorem wpS_vpsrlv {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.shiftLanesBy n.bits 1 a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpsrlv n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.shiftLanesBy n.bits 1 a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpsravd src2, src1, dst`: each lane of `src1` shifted right, arithmetic, by the same lane of `src2`. -/
@[xrule] theorem wpS_vpsrav {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (BitVec.shiftLanesBy n.bits 2 a b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpsrav n dst src1 src2)) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.shiftLanesBy n.bits 2 a b) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vinserti128 $c, src2, src1, dst`: `src1` with the 128-bit half that bit 0 of `c` picks replaced by
`src2`. -/
@[xrule] theorem wpS_vinserti128 {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src1 : AvxRegOrMem w}
    {src2 : AvxRegOrMem .W128} {a : w.type} {b : BitVec 128} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false
      (BitVec.ofLanes w.bits 128 fun i => if i == ((c.toBitVec.take 8)).toNat % 2 then b else a.lane 128 i) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vinserti128 dst src1 src2 (.int64 c))) :: rest) Q E s M :=
  wpS_vex (f := fun a b => BitVec.ofLanes w.bits 128 fun i => if i == ((c.toBitVec.take 8)).toNat % 2 then b else a.lane 128 i)
    (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpblendvb mask, src2, src1, dst`: bytes from `src2` where the top bit of the same byte of `mask` is
set. -/
@[xrule] theorem wpS_vpblendvb {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src1 src2 : AvxRegOrMem w}
    {mask : AvxReg w} {a b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src2 false b) (ha : AvxRdM asz s M src1 false a)
    (hw : AvxVexWrM asz s M dst false (a.blendBytes b (s.zmms.get mask)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpblendvb dst src1 src2 mask)) :: rest) Q E s M :=
  wpS_vex0 (g := fun z => z.get mask) (f := fun a b x => a.blendBytes b x) (fun _ _ _ _ => rfl) hb ha hw h

/-- `vpshufd $c, src, dst`: the dwords of `src` that `c` picks, within each block. -/
@[xrule] theorem wpS_vpshufd {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src : AvxRegOrMem w}
    {b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src false b) (hw : AvxVexWrM asz s M dst false (b.shuffleDwords (c.toBitVec.take 8)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpshufd dst src (.int64 c))) :: rest) Q E s M :=
  wpS_vex1 (al := false) (f := fun b => b.shuffleDwords (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb hw h

/-- `vpshufhw $c, src, dst`: the high words of each block of `src` shuffled by `c`. -/
@[xrule] theorem wpS_vpshufhw {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src : AvxRegOrMem w}
    {b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src false b) (hw : AvxVexWrM asz s M dst false (b.shuffleHighWords (c.toBitVec.take 8)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpshufhw dst src (.int64 c))) :: rest) Q E s M :=
  wpS_vex1 (al := false) (f := fun b => b.shuffleHighWords (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb hw h

/-- `vpshuflw $c, src, dst`: the low words of each block of `src` shuffled by `c`. -/
@[xrule] theorem wpS_vpshuflw {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src : AvxRegOrMem w}
    {b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src false b) (hw : AvxVexWrM asz s M dst false (b.shuffleLowWords (c.toBitVec.take 8)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpshuflw dst src (.int64 c))) :: rest) Q E s M :=
  wpS_vex1 (al := false) (f := fun b => b.shuffleLowWords (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb hw h

/-- `vaesimc src, dst`: `InvMixColumns` of `src`. -/
@[xrule] theorem wpS_vaesimc {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w}
    {b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src false b) (hw : AvxVexWrM asz s M dst false (BitVec.blocks1 Aes.invMixColumns b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vaesimc dst src)) :: rest) Q E s M :=
  wpS_vex1 (al := false) (f := fun b => BitVec.blocks1 Aes.invMixColumns b) (fun _ _ _ _ => rfl) hb hw h

/-- `vaeskeygenassist $c, src, dst`: `SubWord` and `RotWord` of dwords 1 and 3 of `src`, with the round constant `c`. -/
@[xrule] theorem wpS_vaeskeygenassist {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src : AvxRegOrMem w}
    {b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src false b) (hw : AvxVexWrM asz s M dst false (BitVec.blocks1 (Aes.keygenAssist · (c.toBitVec.take 8)) b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vaeskeygenassist dst src (.int64 c))) :: rest) Q E s M :=
  wpS_vex1 (al := false) (f := fun b => BitVec.blocks1 (Aes.keygenAssist · (c.toBitVec.take 8)) b) (fun _ _ _ _ => rfl) hb hw h

/-- `vpermq $c, src, dst`: the quadwords of `src` that two bits of `c` each pick, across the whole vector. -/
@[xrule] theorem wpS_vpermq {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src : AvxRegOrMem w}
    {b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src false b) (hw : AvxVexWrM asz s M dst false (b.permuteQwords (c.toBitVec.take 8)) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpermq dst src (.int64 c))) :: rest) Q E s M :=
  wpS_vex1 (al := false) (f := fun b => b.permuteQwords (c.toBitVec.take 8)) (fun _ _ _ _ => rfl) hb hw h

/-- `vpslldq $c, src, dst`: each 16-byte block of `src` shifted left by the low byte of `c` bytes. -/
@[xrule] theorem wpS_vpslldq {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src : AvxRegOrMem w}
    {b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src false b) (hw : AvxVexWrM asz s M dst false (b.byteShiftLeft (c.toBitVec.take 8).toNat) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpslldq dst src (.int64 c))) :: rest) Q E s M :=
  wpS_vex1 (al := false) (f := fun b => b.byteShiftLeft (c.toBitVec.take 8).toNat) (fun _ _ _ _ => rfl) hb hw h

/-- `vpsrldq $c, src, dst`: each 16-byte block of `src` shifted right by the low byte of `c` bytes. -/
@[xrule] theorem wpS_vpsrldq {asz : Width} {w : AvxWidth} {c : Int64} {dst : AvxDst w} {src : AvxRegOrMem w}
    {b : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src false b) (hw : AvxVexWrM asz s M dst false (b.byteShiftRight (c.toBitVec.take 8).toNat) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpsrldq dst src (.int64 c))) :: rest) Q E s M :=
  wpS_vex1 (al := false) (f := fun b => b.byteShiftRight (c.toBitVec.take 8).toNat) (fun _ _ _ _ => rfl) hb hw h

/-- `vmovdqu src, dst` (unaligned): every bit of a register destination above the operation width cleared. -/
@[xrule] theorem wpS_vmovdqu {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w} {b : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src false b) (hw : AvxVexWrM asz s M dst false b s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vmovdqu dst src)) :: rest) Q E s M :=
  wpS_vex1 (al := false) (f := fun b => b) (fun _ _ _ _ => rfl) hb hw h

/-- `vmovdqa src, dst` (aligned): every bit of a register destination above the operation width cleared. -/
@[xrule] theorem wpS_vmovdqa {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w} {b : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (hw : AvxVexWrM asz s M dst true b s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vmovdqa dst src)) :: rest) Q E s M :=
  wpS_vex1 (al := true) (f := fun b => b) (fun _ _ _ _ => rfl) hb hw h

/-- `vmovups src, dst` (unaligned): every bit of a register destination above the operation width cleared. -/
@[xrule] theorem wpS_vmovups {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w} {b : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src false b) (hw : AvxVexWrM asz s M dst false b s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vmovups dst src)) :: rest) Q E s M :=
  wpS_vex1 (al := false) (f := fun b => b) (fun _ _ _ _ => rfl) hb hw h

/-- `vmovaps src, dst` (aligned): every bit of a register destination above the operation width cleared. -/
@[xrule] theorem wpS_vmovaps {asz : Width} {w : AvxWidth} {dst : AvxDst w} {src : AvxRegOrMem w} {b : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxRdM asz s M src true b) (hw : AvxVexWrM asz s M dst true b s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vmovaps dst src)) :: rest) Q E s M :=
  wpS_vex1 (al := true) (f := fun b => b) (fun _ _ _ _ => rfl) hb hw h

/-- `vpsll* $c, src, dst`: each lane of `src` shifted left (zero from the lane width up), by the low byte of `c`. -/
@[xrule] theorem wpS_vpsll_imm {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {c : Int64} {a : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (ha : AvxRdM asz s M src false a)
    (hw : AvxVexWrM asz s M dst false ((fun (c : Nat) (a : w.type) => a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x <<< c else 0)) (c.toBitVec.take 8).toNat a) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpsll n dst src (.imm8 (.int64 c)))) :: rest) Q E s M :=
  wpS_vexCntImm (f := fun c a => a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x <<< c else 0)) (fun _ _ _ _ => rfl) ha hw h

/-- `vpsll* cnt, src, dst`: each lane of `src` shifted left (zero from the lane width up), by the low quadword of `cnt` (an xmm register or memory). -/
@[xrule] theorem wpS_vpsll {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {cnt : AvxRegOrMem .W128} {a : w.type} {x : BitVec 128} {s' : MachineData} {M' : DataMem → Prop}
    (hc : AvxRdM asz s M cnt false x) (ha : AvxRdM asz s M src false a)
    (hw : AvxVexWrM asz s M dst false ((fun (c : Nat) (a : w.type) => a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x <<< c else 0)) (x.take 64).toNat a) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpsll n dst src (.regOrMem cnt))) :: rest) Q E s M :=
  wpS_vexCnt (f := fun c a => a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x <<< c else 0)) (fun _ _ _ _ => rfl) hc ha hw h

/-- `vpsrl* $c, src, dst`: each lane of `src` shifted right, logical, by the low byte of `c`. -/
@[xrule] theorem wpS_vpsrl_imm {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {c : Int64} {a : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (ha : AvxRdM asz s M src false a)
    (hw : AvxVexWrM asz s M dst false ((fun (c : Nat) (a : w.type) => a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x >>> c else 0)) (c.toBitVec.take 8).toNat a) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpsrl n dst src (.imm8 (.int64 c)))) :: rest) Q E s M :=
  wpS_vexCntImm (f := fun c a => a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x >>> c else 0)) (fun _ _ _ _ => rfl) ha hw h

/-- `vpsrl* cnt, src, dst`: each lane of `src` shifted right, logical, by the low quadword of `cnt` (an xmm register or memory). -/
@[xrule] theorem wpS_vpsrl {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {cnt : AvxRegOrMem .W128} {a : w.type} {x : BitVec 128} {s' : MachineData} {M' : DataMem → Prop}
    (hc : AvxRdM asz s M cnt false x) (ha : AvxRdM asz s M src false a)
    (hw : AvxVexWrM asz s M dst false ((fun (c : Nat) (a : w.type) => a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x >>> c else 0)) (x.take 64).toNat a) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpsrl n dst src (.regOrMem cnt))) :: rest) Q E s M :=
  wpS_vexCnt (f := fun c a => a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x >>> c else 0)) (fun _ _ _ _ => rfl) hc ha hw h

/-- `vpsra* $c, src, dst`: each lane of `src` shifted right, arithmetic, by the low byte of `c`. -/
@[xrule] theorem wpS_vpsra_imm {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {c : Int64} {a : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (ha : AvxRdM asz s M src false a)
    (hw : AvxVexWrM asz s M dst false ((fun (c : Nat) (a : w.type) => a.mapLanes n.toLaneWidth (·.sshiftRight c)) (c.toBitVec.take 8).toNat a) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpsra n dst src (.imm8 (.int64 c)))) :: rest) Q E s M :=
  wpS_vexCntImm (f := fun c a => a.mapLanes n.toLaneWidth (·.sshiftRight c)) (fun _ _ _ _ => rfl) ha hw h

/-- `vpsra* cnt, src, dst`: each lane of `src` shifted right, arithmetic, by the low quadword of `cnt` (an xmm register or memory). -/
@[xrule] theorem wpS_vpsra {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem w}
    {cnt : AvxRegOrMem .W128} {a : w.type} {x : BitVec 128} {s' : MachineData} {M' : DataMem → Prop}
    (hc : AvxRdM asz s M cnt false x) (ha : AvxRdM asz s M src false a)
    (hw : AvxVexWrM asz s M dst false ((fun (c : Nat) (a : w.type) => a.mapLanes n.toLaneWidth (·.sshiftRight c)) (x.take 64).toNat a) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpsra n dst src (.regOrMem cnt))) :: rest) Q E s M :=
  wpS_vexCnt (f := fun c a => a.mapLanes n.toLaneWidth (·.sshiftRight c)) (fun _ _ _ _ => rfl) hc ha hw h

/-- `vpmovzx* src, dst`: the low lanes of `n` bits of `src` zero-extended to `m` bits. -/
@[xrule] theorem wpS_vpmovzx {asz : Width} {w : AvxWidth} {n m : Width} {dst : AvxDst w} {src : AvxRegOrMem .W128}
    {b : BitVec 256} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxPartRdM asz s M src (w.bits / m.bits * n.bits) b)
    (hw : AvxVexWrM asz s M dst false (BitVec.extendLanes w.bits n.bits m.bits false b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpmovzx n m dst src)) :: rest) Q E s M := by
  intro m0 hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  refine hb m0 hm _ _ _ ?_
  exact hw m0 hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- `vpmovsx* src, dst`: the low lanes of `n` bits of `src` sign-extended to `m` bits. -/
@[xrule] theorem wpS_vpmovsx {asz : Width} {w : AvxWidth} {n m : Width} {dst : AvxDst w} {src : AvxRegOrMem .W128}
    {b : BitVec 256} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxPartRdM asz s M src (w.bits / m.bits * n.bits) b)
    (hw : AvxVexWrM asz s M dst false (BitVec.extendLanes w.bits n.bits m.bits true b) s' M') (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpmovsx n m dst src)) :: rest) Q E s M := by
  intro m0 hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  refine hb m0 hm _ _ _ ?_
  exact hw m0 hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- `vpbroadcast* src, dst`: the low lane of `n` bits of `src` in every lane. -/
@[xrule] theorem wpS_vpbroadcast {asz : Width} {w : AvxWidth} {n : Width} {dst : AvxDst w} {src : AvxRegOrMem .W128}
    {b : BitVec 256} {s' : MachineData} {M' : DataMem → Prop}
    (hb : AvxPartRdM asz s M src n.bits b)
    (hw : AvxVexWrM asz s M dst false (BitVec.ofLanes w.bits n.bits fun _ => b.lane n.bits 0) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vpbroadcast n dst src)) :: rest) Q E s M := by
  intro m0 hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  refine hb m0 hm _ _ _ ?_
  exact hw m0 hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- `vptest b, a`: `zf` whether `a & b` is zero, `cf` whether `~a & b` is, the other flags clear. -/
@[xrule] theorem wpS_vptest {asz : Width} {w : AvxWidth} {a b : AvxRegOrMem w} {x y : w.type}
    (hy : AvxRdM asz s M b false y) (hx : AvxRdM asz s M a false x)
    (h : wpS rest Q E { s with status :=
      { cf := (~~~x &&& y) == 0, pf := false, af := false, zf := (x &&& y) == 0, sf := false, of := false } } M) :
    wpS (.instr (.avx asz w (.vptest a b)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  refine hy m hm _ _ _ ?_
  refine hx m hm _ _ _ ?_
  simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m hm⟩

/-- `vpextr* $c, src, dst`: lane `c` (modulo the lanes of an xmm register) of `n` bits of `src`,
zero-extended into `dst`. -/
@[xrule] theorem wpS_vpextr {asz : Width} {w : AvxWidth} {n w' : Width} {dst : Dst w'} {src : AvxReg w}
    {c : Int64} {s' : MachineData} {M' : DataMem → Prop}
    (hw : WrM asz s M dst (((s.zmms.get src).lane n.bits ((c.toBitVec.take 8).toNat % (128 / n.bits))).zeroExtend
      w'.bits) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.avx asz w (.vpextr n dst src (.int64 c))) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  exact hw m hm s.status _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- `vpinsr* $c, src2, %xmm_q, %xmm_r`: `xmm_q` with lane `c` of `n` bits replaced by the low `n` bits of
`src2`; the bits of `r` above 128 cleared. -/
@[xrule] theorem wpS_vpinsr {asz : Width} {n w' : Width} {r q : RegMm} {src : RegOrMem w'} {c : Int64}
    {v : w'.type} (hv : RdM asz s M src v)
    (h : wpS rest Q E (setVex s r (((s.zmms.get512 q).take 128).insertLane n.bits
      ((c.toBitVec.take 8).toNat % (128 / n.bits)) (v.take n.bits))) M) :
    wpS (.instr (.avx asz .W128 (.vpinsr n (.xmm r) (.xmm q) src (.int64 c))) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  refine hv m hm _ _ _ ?_
  simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m hm⟩

/-- `vextracti128 $c, src, dst`: the 128-bit half of `src` that bit 0 of `c` picks. -/
@[xrule] theorem wpS_vextracti128 {asz : Width} {w : AvxWidth} {dst : AvxDst .W128} {src : AvxReg w} {c : Int64}
    {s' : MachineData} {M' : DataMem → Prop}
    (hw : AvxVexWrM asz s M dst false ((s.zmms.get src).lane 128 ((c.toBitVec.take 8).toNat % 2)) s' M')
    (h : wpS rest Q E s' M') :
    wpS (.instr (.avx asz w (.vextracti128 dst src (.int64 c))) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  exact hw m hm _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- `vmovd`/`vmovq src, %xmm` from a general-purpose register or memory: the value zero-extended, every bit
of the register above cleared. -/
@[xrule] theorem wpS_vmovIn {asz : Width} {n : Width} {r : RegMm} {src : RegOrMem n} {v : n.type}
    (hv : RdM asz s M src v) (h : wpS rest Q E (setVex s r (v.zeroExtend 128)) M) :
    wpS (.instr (.avx asz .W128 (.vmovIn n (.xmm r) src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  refine hv m hm _ _ _ ?_
  simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m hm⟩

/-- `vmovd`/`vmovq %xmm, dst` to a general-purpose register or memory: the low `n` bits. -/
@[xrule] theorem wpS_vmovOut {asz : Width} {w : AvxWidth} {n : Width} {dst : Dst n} {src : AvxReg w}
    {s' : MachineData} {M' : DataMem → Prop}
    (hw : WrM asz s M dst ((s.zmms.get src).take n.bits) s' M') (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.avx asz w (.vmovOut n dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  exact hw m hm s.status _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- `vmovq %xmm, %xmm`: the low quadword, zero-extended, every bit of the register above cleared. -/
@[xrule] theorem wpS_vmovq {asz : Width} {r q : RegMm} :
    wpS rest Q E (setVex s r (((s.zmms.get512 q).take 128 |>.take 64).zeroExtend 128)) M →
    wpS (.instr (.avx asz .W128 (.vmovq (.xmm r) (.xmm q))) :: rest) Q E s M := by
  intro h m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  exact Or.inl ⟨rfl, h m hm⟩

/-- `vzeroupper`: every bit of every vector register above 128 cleared. -/
@[xrule] theorem wpS_vzeroupper {asz : Width} {w : AvxWidth} :
    wpS rest Q E { s with zmms := s.zmms.zeroUpper } M →
    wpS (.instr (.avx asz w .vzeroupper) :: rest) Q E s M := by
  intro h m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, AvxOperation.interp]
  exact Or.inl ⟨rfl, h m hm⟩

end X86WP
