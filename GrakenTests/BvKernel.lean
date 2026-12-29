-- Graken's own file (Apache License 2.0; see NOTICE), not from DeepMind: bv_kernel (DeepMind's
-- ProofLib.BV.KernelSat) on the bit-vector facts X86WP's proofs meet.
module

import ProofLib.BV.KernelSat

/-!
# `bv_kernel` on the facts of x86-64 proofs

`bv_kernel` (DeepMind's `ProofLib/BV/KernelSat.lean`, code-verification af5086ea) proves a fixed-width
bit-vector goal by `bv_normalize`, bit-blasting into an AIG with a proof for each bit, a refutation by the
`cadical` that ships beside `lean`, and the LRAT proof trimmed and rebuilt as a term the kernel checks:
no `Lean.ofReduceBool`, so only Lean's three standard axioms, which con-leche and con-ron accept
(`tools/deepmind/recheck-bv.sh` re-checks the theorems below in both).

The facts are the ones Kraken's x86-64 semantics and X86WP's rules leave to arithmetic: `add` and `lea`
(the carry-save identity, which DeepMind's own `kernel_add_eq_xor_plus_carry_64` states at 64 bits, here at
8, 16, 32 and 64, and the carry and borrow that `cf` reads), a 32-bit result written to a 64-bit register,
`xor`, `rol` and `ror` (`BitVec.rotateLeft`, as Kraken's `.rol` computes it, and as two shifts, the
ChaCha20 quarter-round step that goose-lean's `qr_step` proves), `shl`, `shr` and `sar`, and `movzx`,
`movsx` and `movsxd`. Each theorem's axioms are checked below, and a false goal is refused.
-/

namespace GrakenTests.BvKernel

public section

/-! ## `add` and `lea` -/

theorem add_xor_and_8 (x y : BitVec 8) : x + y = (x ^^^ y) + ((x &&& y) <<< 1) := by bv_kernel
theorem add_xor_and_16 (x y : BitVec 16) : x + y = (x ^^^ y) + ((x &&& y) <<< 1) := by bv_kernel
theorem add_xor_and_32 (x y : BitVec 32) : x + y = (x ^^^ y) + ((x &&& y) <<< 1) := by bv_kernel
theorem add_xor_and_64 (x y : BitVec 64) : x + y = (x ^^^ y) + ((x &&& y) <<< 1) := by bv_kernel

/-- `add`'s carry (x86's `cf`) is the 65th bit of the sum, and is set exactly when the sum wraps. -/
theorem add_carry_64 (x y : BitVec 64) :
    (x.setWidth 65 + y.setWidth 65).getLsbD 64 = (x + y).ult x := by bv_kernel

/-- `sub`'s borrow (`cf` after `sub` and `cmp`) is the 33rd bit of the difference. -/
theorem sub_borrow_32 (x y : BitVec 32) :
    (x.setWidth 33 - y.setWidth 33).getLsbD 32 = x.ult y := by bv_kernel

/-- A 32-bit `add` writes its sum zero-extended to the 64-bit register. -/
theorem add32_zext (a b : BitVec 64) :
    (a.setWidth 32 + b.setWidth 32).setWidth 64 = (a + b) &&& 0xffffffff#64 := by bv_kernel

theorem lea_scaled_64 (b i : BitVec 64) : b + i * 8#64 + 16#64 = b + (i <<< 3) + 16#64 := by
  bv_kernel

/-! ## `xor` -/

theorem xor32_zext (a b : BitVec 64) :
    (a.setWidth 32 ^^^ b.setWidth 32).setWidth 64 = (a ^^^ b) &&& 0xffffffff#64 := by bv_kernel
theorem xor_self_cancel_16 (x y : BitVec 16) : (x ^^^ y) ^^^ y = x := by bv_kernel
theorem xor_ones_64 (x : BitVec 64) : x ^^^ 0xffffffffffffffff#64 = 0#64 - x - 1#64 := by bv_kernel

/-! ## `rol` and `ror` -/

theorem rotl_shifts_8 (x : BitVec 8) : x.rotateLeft 3 = (x <<< 3) ||| (x >>> 5) := by bv_kernel
theorem rotl8_bswap_16 (x : BitVec 16) : x.rotateLeft 8 = x.extractLsb' 0 8 ++ x.extractLsb' 8 8 := by
  bv_kernel
theorem rotl_shifts_32 (x : BitVec 32) : x.rotateLeft 7 = (x <<< 7) ||| (x >>> 25) := by bv_kernel
theorem rotr_rotl_64 (x : BitVec 64) : x.rotateRight 13 = x.rotateLeft 51 := by bv_kernel

/-- A step of ChaCha20's quarter round: add, xor, rotate by 16. -/
theorem qr_step_32 (a b d : BitVec 32) :
    ((a + b) ^^^ d).rotateLeft 16 = (((a + b) ^^^ d) <<< 16) ||| (((a + b) ^^^ d) >>> 16) := by
  bv_kernel

/-! ## `shl`, `shr` and `sar` -/

theorem shl_mul_64 (x : BitVec 64) : x <<< 3 = x * 8#64 := by bv_kernel
theorem shl_shr_mask_32 (x : BitVec 32) : (x <<< 4) >>> 4 = x &&& 0x0fffffff#32 := by bv_kernel

/-- `sar` by 63 spreads the sign: 0 or all ones. -/
theorem sar_sign_64 (x : BitVec 64) : x.sshiftRight 63 = 0#64 - (x >>> 63) := by bv_kernel
theorem sar_shr_16 (x : BitVec 16) (h : x.msb = false) : x.sshiftRight 5 = x >>> 5 := by bv_kernel

/-! ## `movzx`, `movsx` and `movsxd` -/

theorem movzx_8_64 (b : BitVec 8) : (b.setWidth 32).setWidth 64 = b.setWidth 64 := by bv_kernel
theorem movsx_8_64 (b : BitVec 8) : (b.signExtend 32).signExtend 64 = b.signExtend 64 := by bv_kernel
theorem movsx_16_low (h : BitVec 16) : (h.signExtend 64).extractLsb' 0 16 = h := by bv_kernel
theorem movsxd_high (x : BitVec 32) :
    (x.signExtend 64).sshiftRight 32 = (x.sshiftRight 31).signExtend 64 := by bv_kernel
theorem zext_trunc_32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by bv_kernel

end

/-! ## A false goal is refused

A rotation written with one shift off by one: `cadical` finds the counterexample. -/

/-- error: bv_kernel: goal is not valid (SAT solver found a counterexample) -/
#guard_msgs in
example (x : BitVec 32) : x.rotateLeft 7 = (x <<< 7) ||| (x >>> 24) := by bv_kernel

/-! ## The standard axioms only -/

/-- info: 'GrakenTests.BvKernel.add_xor_and_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_xor_and_8
/-- info: 'GrakenTests.BvKernel.add_xor_and_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_xor_and_16
/-- info: 'GrakenTests.BvKernel.add_xor_and_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_xor_and_32
/-- info: 'GrakenTests.BvKernel.add_xor_and_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_xor_and_64
/-- info: 'GrakenTests.BvKernel.add_carry_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_carry_64
/-- info: 'GrakenTests.BvKernel.sub_borrow_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sub_borrow_32
/-- info: 'GrakenTests.BvKernel.add32_zext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add32_zext
/-- info: 'GrakenTests.BvKernel.lea_scaled_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lea_scaled_64
/-- info: 'GrakenTests.BvKernel.xor32_zext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xor32_zext
/-- info: 'GrakenTests.BvKernel.xor_self_cancel_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xor_self_cancel_16
/-- info: 'GrakenTests.BvKernel.xor_ones_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xor_ones_64
/-- info: 'GrakenTests.BvKernel.rotl_shifts_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rotl_shifts_8
/-- info: 'GrakenTests.BvKernel.rotl8_bswap_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rotl8_bswap_16
/-- info: 'GrakenTests.BvKernel.rotl_shifts_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rotl_shifts_32
/-- info: 'GrakenTests.BvKernel.rotr_rotl_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rotr_rotl_64
/-- info: 'GrakenTests.BvKernel.qr_step_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qr_step_32
/-- info: 'GrakenTests.BvKernel.shl_mul_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shl_mul_64
/-- info: 'GrakenTests.BvKernel.shl_shr_mask_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shl_shr_mask_32
/-- info: 'GrakenTests.BvKernel.sar_sign_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sar_sign_64
/-- info: 'GrakenTests.BvKernel.sar_shr_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sar_shr_16
/-- info: 'GrakenTests.BvKernel.movzx_8_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms movzx_8_64
/-- info: 'GrakenTests.BvKernel.movsx_8_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms movsx_8_64
/-- info: 'GrakenTests.BvKernel.movsx_16_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms movsx_16_low
/-- info: 'GrakenTests.BvKernel.movsxd_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms movsxd_high
/-- info: 'GrakenTests.BvKernel.zext_trunc_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zext_trunc_32

end GrakenTests.BvKernel
