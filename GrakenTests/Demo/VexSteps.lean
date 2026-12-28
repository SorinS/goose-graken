-- Graken's own file (Apache License 2.0; see NOTICE).
module

public import X86WP.Loop.Tactic
public import X86WP.Rules.Vec
public import AsmRead
public import Graken.Nasm.AsmText
public import Kraken.X64.Parser
meta import Kraken.X64.Parser

/-!
# X86WP's rules step through VEX code

`tests/simd/vex/vexmix.asm` is a routine of VEX and SSE instructions (moves, broadcasts, lane arithmetic,
permutes, shifts, blends, extracts, VPCLMULQDQ and VAES on ymm, `vptest`, `vzeroupper`) with no purpose but
this test: `xrun` steps through all of it with the rules of `X86WP/Rules/Vec.lean`, discharging their facts
about the vector operands by itself, and the routine meets a contract that asks nothing of its result. The
value of a routine is proved as in `GrakenTests/Demo/Clmul.lean`.
-/

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace GrakenTests.Demo.VexSteps

@[expose] public section

asm_text_nasm text from "../../tests/simd/vex/MANIFEST" sha256 "80b2847769b4b8e7df1052c4a0e076d69bcda3800b193cc848c692b861cf3895" allowed "../../tools/asmread/allowed-instructions.tsv"

abbrev code : Program := text.fn.vexmix

variable [XHost]

/-- A contract that asks nothing of the result: the routine returns, keeps the callee-saved registers and
touches no memory. -/
def vexC : Contract Unit where
  pre _ _ := emp
  post _ _ _ := emp

omit [XHost] in
theorem vexC_pre (x : Unit) (t : MachineData) : vexC.pre x t = emp := rfl

omit [XHost] in
theorem vexC_post (x : Unit) (t s : MachineData) : vexC.post x t s = emp := rfl

inductive Cut | entry

def cuts (x : Unit) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "vexmix"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        vexC.args x s ∧ vexC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (vexC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

omit [XHost] in
theorem vx_ret {x : Unit} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗ (emp ∗ R)) :
    vexC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  rw [vexC_post, BitVec.sub_zero]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Unit) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (vexC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, _, _, hrs⟩ := hpre
  xrun hk
  xend
  refine vx_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_
  rw [hsp, vexC_pre] at hm; xsep hm

/-- **`vexmix` meets its contract.** -/
theorem vexmix_meets_code {k : Nat} (hk : XInfixAt code k) :
    vexC.Meets 0 (Kraken.Labels.label! "vexmix") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

/--
info: 'GrakenTests.Demo.VexSteps.vexmix_meets_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms vexmix_meets_code

end

end GrakenTests.Demo.VexSteps
