-- Graken's own file (Apache License 2.0; see NOTICE).
module

public import X86WP.Loop.Tactic
public import X86WP.Rules.Vec
public import AsmRead
public import Graken.Nasm.AsmText
public import Kraken.X64.Parser
meta import Kraken.X64.Parser

/-!
# A NASM routine with PCLMULQDQ, proved

`clmul64(a, b)` (`tests/simd/clmul/clmul64.asm`) returns in `rdx:rax` the carry-less product of two 64-bit
polynomials over GF(2), the step of GHASH and of CRC folding: two SSE2 `movq` into xmm registers, PCLMULQDQ,
`movq` and SSE4.1's `pextrq` back. `asm_text_nasm` reads the file, pinned by its SHA-256, through the NASM code
reader and the allowed list; X86WP's rules for the vector instructions (`X86WP/Rules/Vec.lean`) step
through it; the contract says that `rdx:rax` is `BitVec.clmul a b`, Kraken's carry-less product (checked
against Intel's white paper in `Kraken/X64/CryptoTests.lean`). The proof follows goose-lean's `add3`
(`asm/GooseAsm/Add3.lean`), and uses the standard axioms only.
-/

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace GrakenTests.Demo.Clmul

@[expose] public section

asm_text_nasm text from "../../tests/simd/clmul/MANIFEST" sha256 "85dd0df34d29b02bf508f2e67ecc04287dac8e730e38a0a6a1bb9a7128ecd9c0" allowed "../../tools/asmread/allowed-instructions.tsv"

/-- The code the proof steps through: the file, as `asm_text_nasm` declared it. -/
abbrev code : Program := text.fn.clmul64

/-! ## The lanes of the product -/

theorem ofLanes_one (f : Nat → BitVec 128) : BitVec.ofLanes 128 128 f = f 0 := by
  simp [BitVec.ofLanes]

theorem lane0_setWidth (a : BitVec 64) : (a.setWidth 128).lane 64 0 = a := by
  ext i hi
  simp [BitVec.lane, show i < 128 by omega, BitVec.getLsbD_eq_getElem hi]

/-- `pclmulqdq $0` of two quadwords zero-extended into xmm registers is their carry-less product. -/
theorem clmulQwords_low (a b : BitVec 64) :
    BitVec.clmulQwords (a.setWidth 128) (b.setWidth 128) 0#8 = BitVec.clmul a b := by
  simp only [BitVec.clmulQwords, ofLanes_one]
  simp [lane0_setWidth]

/-- The high quadword (`pextrq $1`) above the low one (`movq`) is the whole register. -/
theorem halves (y : BitVec 128) : y.lane 64 1 ++ y.extractLsb' 0 64 = y := by
  ext i hi
  rw [BitVec.getElem_append]
  split
  · simp only [BitVec.getElem_extractLsb', Nat.zero_add]
    exact BitVec.getLsbD_eq_getElem _
  · simp only [BitVec.lane, BitVec.getElem_extractLsb']
    rw [show 64 * 1 + (i - 64) = i by omega]
    exact BitVec.getLsbD_eq_getElem _

/-! ## The contract and the proof -/

/-- The ghost values of a call: the two polynomials. -/
structure Args where
  a : BitVec 64
  b : BitVec 64

variable [XHost]

/-- **`clmul64`'s contract**: it touches no memory, and returns the carry-less product of `rdi` and `rsi`,
its high quadword in `rdx` and its low one in `rax`. -/
def clmulC : Contract Args where
  pre _ _ := emp
  args x t := t.regs.rdi.toBitVec = x.a ∧ t.regs.rsi.toBitVec = x.b
  post _ _ _ := emp
  res x _ s := s.regs.rdx.toBitVec ++ s.regs.rax.toBitVec = BitVec.clmul x.a x.b

omit [XHost] in
theorem clmulC_pre (x : Args) (t : MachineData) : clmulC.pre x t = emp := rfl

omit [XHost] in
theorem clmulC_post (x : Args) (t s : MachineData) : clmulC.post x t s = emp := rfl

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "clmul64"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        clmulC.args x s ∧ clmulC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (clmulC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

omit [XHost] in
/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem cl_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rdx.toBitVec ++ st.regs.rax.toBitVec = BitVec.clmul x.a x.b)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗ (emp ∗ R)) :
    clmulC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  rw [clmulC_post, BitVec.sub_zero]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (clmulC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi⟩, _, hrs⟩ := hpre
  xrun hk
  xend
  rename_i va hva
  simp only [RegZmms.get, AvxReg.base, RegZmms.get512, take_eq_setWidth, setWidth128_replaceLow_zmm] at hv hva
  rw [hdi, hsi, clmulQwords_low] at hv hva
  refine cl_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
  · show v ++ va = BitVec.clmul x.a x.b
    rw [← hv, ← hva]; exact halves _
  · rw [hsp, clmulC_pre] at hm; xsep hm

/-- **`clmul64` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem clmul64_meets_code {k : Nat} (hk : XInfixAt code k) :
    clmulC.Meets 0 (Kraken.Labels.label! "clmul64") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

/--
info: 'GrakenTests.Demo.Clmul.clmul64_meets_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms clmul64_meets_code

end

end GrakenTests.Demo.Clmul
