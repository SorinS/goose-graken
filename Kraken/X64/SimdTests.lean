-- Graken's own file (Apache License 2.0; see NOTICE), not from Kraken.
module

import Kraken.X64.Semantics
meta import Kraken.X64.Semantics

open Kraken (Labels)
open Kraken.X64

/-!
# The integer SSE and AVX operations against the SDM's examples

Concrete evaluations of the lane operations of the SSE2 to SSE4.2 and AVX2 integer instructions, with values
worked out from the SDM's pseudocode, and of what memory their narrow sources read. The hardware corpus
(`Kraken/X64/Test/asm`) checks the same instructions against a processor.
-/

private partial def accessChecks :
    Effects → Option (List (Nat × Nat) × List (Nat × Nat))
  | .done _ => some ([], [])
  | .require_read_access p ok => (accessChecks (ok ())).map fun (rs, ws) => ((p.lower.val, p.upper.val) :: rs, ws)
  | .require_write_access p ok => (accessChecks (ok ())).map fun (rs, ws) => (rs, (p.lower.val, p.upper.val) :: ws)
  | .require_exec_access _ ok => accessChecks (ok ())
  | @Kraken.Effects.undefined _ _ t cont => accessChecks (cont (t.from_hash 0))
  | _ => none

/-- The final state of a run whose access checks all pass. -/
private partial def final : Effects → Option MachineData
  | .done st => some st.data
  | .require_read_access _ ok => final (ok ())
  | .require_write_access _ ok => final (ok ())
  | .require_exec_access _ ok => final (ok ())
  | _ => none

/-- 64 bytes of data memory at `0x1000`, the byte at `0x1000 + i` holding `i`. -/
private def s : MachineData := { dmem := ((List.range 64).map (·.toUInt8)).At 0x1000 }

private def runAvx {w} (op : AvxOperation w) (st : MachineData := s) : Effects :=
  let : Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  op.interp ⟨0, 1⟩ st (fun s => .done ⟨s, 1⟩)

private def at0x1008 : AvxRegOrMem .W128 := .mem { base := none, idx := none, disp := .int64 0x1008 }

/-! ## Narrow sources read no more memory than they use -/

-- `pmovzxbw` reads 8 bytes, `pmovzxbq` 2, `vpmovzxbw` of a ymm register 16; unaligned, without a fault.
#guard accessChecks (runAvx (w := .W128) (.pmovzx .W8 .W16 (.avx (.xmm .mm0)) at0x1008)) == some ([(0x1008, 0x1010)], [])
#guard accessChecks (runAvx (w := .W128) (.pmovzx .W8 .W64 (.avx (.xmm .mm0)) at0x1008)) == some ([(0x1008, 0x100a)], [])
#guard accessChecks (runAvx (w := .W128) (.pmovsx .W16 .W32 (.avx (.xmm .mm0)) at0x1008)) == some ([(0x1008, 0x1010)], [])

-- ... and zero- or sign-extend those bytes.
#guard (final (runAvx (w := .W128) (.pmovzx .W8 .W16 (.avx (.xmm .mm0)) at0x1008))).map
  (fun st => (st.zmms.get512 .mm0).setWidth 128) == some 0x000f_000e_000d_000c_000b_000a_0009_0008#128

/-! ## Lane operations -/

-- Saturation: words to signed and unsigned bytes, dwords to signed and unsigned words.
#guard BitVec.pack (w := 128) 16 true (0x8000_7fff_0080_ff7f_ff80_0001_ffff_0000#128) 0#128 ==
  0x0000000000000000_80_7f_7f_80_80_01_ff_00#128
#guard BitVec.pack (w := 128) 16 false (0x8000_7fff_0080_ff7f_ff80_0001_ffff_0000#128) 0#128 ==
  0x0000000000000000_00_ff_80_00_00_01_00_00#128
#guard BitVec.pack (w := 128) 32 false (0x80000000_0001ffff_0000ffff_00000001#128) 0#128 ==
  0x0000000000000000_0000_ffff_ffff_0001#128
-- In each 16-byte block of a ymm register, the block's lanes of the first source, then of the second.
#guard BitVec.pack (w := 256) 32 true (0x00000004_00000003_00000002_00000001_00000008_00000007_00000006_00000005#256)
    (0x0000000c_0000000b_0000000a_00000009_00000010_0000000f_0000000e_0000000d#256) ==
  0x000c_000b_000a_0009_0004_0003_0002_0001_0010_000f_000e_000d_0008_0007_0006_0005#256

-- `pmulhw`: the high word of the signed product; `pmuludq`: the low dwords of each quadword, unsigned.
#guard BitVec.packedBinOp (simdW := .W128) .W16 (fun x y => BitVec.ofInt 16 ((x.toInt * y.toInt) >>> 16))
    (0x0000000000000000_8000_7fff_ffff_0100#128) (0x0000000000000000_8000_7fff_ffff_0100#128) ==
  0x0000000000000000_4000_3fff_0000_0001#128
#guard (0x00000005_ffffffff_00000007_ffffffff#128).mulEvenDwords 0x00000009_ffffffff_0000000b_00000002#128 ==
  0xfffffffe00000001_00000001fffffffe#128

-- Byte shifts within each 16-byte block, and past it.
#guard (0x0f0e0d0c0b0a09080706050403020100#128).byteShiftLeft 3 == 0x0c0b0a09080706050403020100000000#128
#guard (0x0f0e0d0c0b0a09080706050403020100#128).byteShiftRight 3 == 0x0000000f0e0d0c0b0a09080706050403#128
#guard (0x0f0e0d0c0b0a09080706050403020100#128).byteShiftLeft 16 == 0#128
#guard BitVec.byteShiftRight (w := 256) (BitVec.allOnes 256) 8 ==
  0x0000000000000000ffffffffffffffff_0000000000000000ffffffffffffffff#256

-- `pshufhw $0x1b` reverses the high words, `pshuflw $0x1b` the low ones.
#guard (0x7777_6666_5555_4444_3333_2222_1111_0000#128).shuffleHighWords 0x1b#8 ==
  0x4444_5555_6666_7777_3333_2222_1111_0000#128
#guard (0x7777_6666_5555_4444_3333_2222_1111_0000#128).shuffleLowWords 0x1b#8 ==
  0x7777_6666_5555_4444_0000_1111_2222_3333#128

-- `pblendvb` by the top bit of each mask byte.
#guard (0x0000000000000000_0000000000000000#128).blendBytes (BitVec.allOnes 128)
    0x80_7f_ff_00_80_7f_ff_00_80_7f_ff_00_80_7f_ff_00#128 ==
  0xff_00_ff_00_ff_00_ff_00_ff_00_ff_00_ff_00_ff_00#128

-- Widening: zero and sign extension of the low lanes.
#guard BitVec.extendLanes 128 8 32 true (0x00000000000000000000000080_7f_ff_01#256) ==
  0xffffff80_0000007f_ffffffff_00000001#128
#guard BitVec.extendLanes 256 16 64 false (0x0000000000000000_8000_7fff_ffff_0001#256) ==
  0x0000000000008000_0000000000007fff_000000000000ffff_0000000000000001#256
-- A zmm destination from lanes of half its width uses all 256 bits of the source (`vpmovsxdq m256, %zmm`).
#guard BitVec.extendLanes 512 32 64 true
    (0x80000000_7fffffff_00000001_ffffffff_00000000_00000002_fffffffe_12345678#256) ==
  0xffffffff80000000_000000007fffffff_0000000000000001_ffffffffffffffff_0000000000000000_0000000000000002_fffffffffffffffe_0000000012345678#512

-- `pinsrb $5` replaces byte 5 alone.
#guard (0#128).insertLane 8 5 0xab#8 == 0x0000000000000000_0000ab0000000000#128

-- `pcmpgt` compares signed lanes; the minima and maxima by sign.
#guard BitVec.packedBinOp (simdW := .W128) .W32 (fun x y => if y.slt x then BitVec.allOnes _ else 0)
    (0x80000000_7fffffff_00000001_ffffffff#128) (0x7fffffff_80000000_00000000_00000000#128) ==
  0x00000000_ffffffff_ffffffff_00000000#128
#guard BitVec.packedBinOp (simdW := .W128) .W8 (fun x y => if x.ult y then x else y)
    (0x00000000000000000000000000_80_7f_ff#128) (0x00000000000000000000000000_7f_80_01#128) ==
  0x00000000000000000000000000_7f_7f_01#128
#guard BitVec.packedBinOp (simdW := .W128) .W8 (fun x y => if x.slt y then x else y)
    (0x00000000000000000000000000_80_7f_ff#128) (0x00000000000000000000000000_7f_80_01#128) ==
  0x00000000000000000000000000_80_80_ff#128

/-! ## `ptest` -/

#guard match runAvx (w := .W128) (.ptest (.avx (.xmm .mm1)) (.avx (.xmm .mm2)))
    { s with zmms := ({} : RegZmms).set512 .mm1 0xf0#512 |>.set512 .mm2 0x0f#512 } with
  | .done st => st.data.status.zf && !st.data.status.cf && !st.data.status.of
  | _ => false

/-! ## The VEX forms

A VEX form reads its first source from a register of its own and clears every bit of the destination register
above the operation width; the legacy form keeps them. AVX2 adds permutes across the 128-bit halves, broadcasts,
blends of dwords and shifts of each lane by a count of its own. -/

/-- All ones in zmm0, byte `i` of zmm1 holding `i` and byte `i` of zmm2 holding `0x80 + i`. -/
private def vs : MachineData :=
  { s with zmms := ({} : RegZmms).set512 .mm0 (BitVec.allOnes 512)
      |>.set512 .mm1 (BitVec.ofLanes 512 8 fun i => BitVec.ofNat 8 i)
      |>.set512 .mm2 (BitVec.ofLanes 512 8 fun i => BitVec.ofNat 8 (0x80 + i)) }

private def zmm (r : RegMm) : Option MachineData → Option (BitVec 512) := Option.map (·.zmms.get512 r)

-- `vpsubb %xmm2, %xmm1, %xmm0` clears zmm0 above 128 bits; `psubb %xmm1, %xmm0` keeps them.
#guard (zmm .mm0 (final (runAvx (w := .W128) (.vpsub .W8 (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) (.avx (.xmm .mm2))) vs))).map
  (·.extractLsb' 128 384) == some 0#384
#guard (zmm .mm0 (final (runAvx (w := .W128) (.psub .W8 (.avx (.xmm .mm0)) (.avx (.xmm .mm1))) vs))).map
  (·.extractLsb' 128 384) == some (BitVec.allOnes 384)
-- The first source is `src1`: `vpsubb` is `src1 - src2` (0x80 - 0 = 0x80 in every byte here).
#guard (zmm .mm0 (final (runAvx (w := .W128) (.vpsub .W8 (.avx (.xmm .mm0)) (.avx (.xmm .mm2)) (.avx (.xmm .mm1))) vs))).map
  (·.setWidth 128) == some (BitVec.ofLanes 128 8 fun _ => 0x80#8)

-- `vpermd` picks dwords across the whole vector, by indices modulo 8.
#guard BitVec.permuteLanes (w := 256) 32 (BitVec.ofLanes 256 32 fun i => BitVec.ofNat 32 (15 - i))
    (BitVec.ofLanes 256 32 fun i => BitVec.ofNat 32 (100 + i)) ==
  BitVec.ofLanes 256 32 fun i => BitVec.ofNat 32 (107 - i)
-- `vpermq $0x1b` reverses the quadwords.
#guard (BitVec.ofLanes 256 64 fun i => BitVec.ofNat 64 i).permuteQwords 0x1b#8 ==
  BitVec.ofLanes 256 64 fun i => BitVec.ofNat 64 (3 - i)
-- `vpblendd $0xa5`: dwords 0, 2, 5, 7 from the second source.
#guard BitVec.blendDwords (w := 256) 0 (BitVec.allOnes 256) 0xa5#8 ==
  0xffffffff_00000000_ffffffff_00000000_00000000_ffffffff_00000000_ffffffff#256
-- `vpsllvd`, `vpsrlvd`, `vpsravd` by 0, 1, 31 and 32: a count of the lane width or more gives zero, or the sign.
#guard BitVec.shiftLanesBy (w := 128) 32 0 (BitVec.ofLanes 128 32 fun _ => 0x80000001#32)
    0x00000020_0000001f_00000001_00000000#128 == 0x00000000_80000000_00000002_80000001#128
#guard BitVec.shiftLanesBy (w := 128) 32 1 (BitVec.ofLanes 128 32 fun _ => 0x80000001#32)
    0x00000020_0000001f_00000001_00000000#128 == 0x00000000_00000001_40000000_80000001#128
#guard BitVec.shiftLanesBy (w := 128) 32 2 (BitVec.ofLanes 128 32 fun _ => 0x80000001#32)
    0x00000020_0000001f_00000001_00000000#128 == 0xffffffff_ffffffff_c0000000_80000001#128

-- `vpbroadcastb` of memory reads one byte; `vpmovzxbw` into a ymm register reads 16; `vinserti128` 16, unaligned.
#guard accessChecks (runAvx (w := .W256) (.vpbroadcast .W8 (.avx (.ymm .mm0)) at0x1008)) == some ([(0x1008, 0x1009)], [])
#guard accessChecks (runAvx (w := .W256) (.vpmovzx .W8 .W16 (.avx (.ymm .mm0)) at0x1008)) == some ([(0x1008, 0x1018)], [])
#guard accessChecks (runAvx (w := .W256) (.vinserti128 (.avx (.ymm .mm0)) (.avx (.ymm .mm1)) at0x1008 (.int64 1))) ==
  some ([(0x1008, 0x1018)], [])
-- `vpbroadcastb` puts byte 8 of memory in every byte of ymm0, and clears zmm0 above.
#guard zmm .mm0 (final (runAvx (w := .W256) (.vpbroadcast .W8 (.avx (.ymm .mm0)) at0x1008))) ==
  some ((BitVec.ofLanes 256 8 fun _ => 8#8).setWidth 512)
-- `vinserti128 $1`: the high half from memory (bytes 8..23), the low half from ymm1 (bytes 0..15).
#guard zmm .mm0 (final (runAvx (w := .W256) (.vinserti128 (.avx (.ymm .mm0)) (.avx (.ymm .mm1)) at0x1008 (.int64 1)) vs)) ==
  some ((BitVec.ofLanes 256 8 fun i => BitVec.ofNat 8 (if i < 16 then i else i - 8)).setWidth 512)
-- `vextracti128 $1, %ymm2, %xmm0`: bytes 16..31 of ymm2, zmm0 cleared above.
#guard zmm .mm0 (final (runAvx (w := .W256) (.vextracti128 (.avx (.xmm .mm0)) (.ymm .mm2) (.int64 1)) vs)) ==
  some ((BitVec.ofLanes 128 8 fun i => BitVec.ofNat 8 (0x90 + i)).setWidth 512)
-- `vpblendvb %xmm2, %xmm0, %xmm1, %xmm3`: the mask in xmm2 has its top bit set in every byte, so xmm3 is xmm0.
#guard zmm .mm3 (final (runAvx (w := .W128) (.vpblendvb (.avx (.xmm .mm3)) (.avx (.xmm .mm1)) (.avx (.xmm .mm0)) (.xmm .mm2)) vs)) ==
  some ((BitVec.allOnes 128).setWidth 512)
-- `vptest %ymm2, %ymm1`: ymm1 & ymm2 is not zero (zf clear), ~ymm1 & ymm2 is (cf clear: 0x80 + i has a bit
-- that i lacks).
#guard (final (runAvx (w := .W256) (.vptest (.avx (.ymm .mm1)) (.avx (.ymm .mm2))) vs)).map
  (fun st => (st.status.zf, st.status.cf)) == some (false, false)
#guard (final (runAvx (w := .W256) (.vptest (.avx (.ymm .mm0)) (.avx (.ymm .mm2))) vs)).map
  (fun st => (st.status.zf, st.status.cf)) == some (false, true)
