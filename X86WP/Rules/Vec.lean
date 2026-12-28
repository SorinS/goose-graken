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

end X86WP
