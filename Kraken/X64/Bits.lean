-- Graken's own file (Apache License 2.0; see NOTICE), not from Kraken.
module

public import Kraken.BitVec

@[expose] public section

/-!
# Bit manipulation and CRC32

The operations of `pdep` and `pext` (BMI2) and of `crc32` (SSE4.2), as the SDM's pseudocode states them
(volume 2).
-/

namespace Kraken.X64

/-- `pdep`: the low bits of `src`, in order, deposited at the set bits of `mask` (from the lowest up); every
other bit zero. -/
def _root_.BitVec.pdep {n : Nat} (src mask : BitVec n) : BitVec n :=
  ((List.range n).foldl (fun (acc, k) m =>
    if mask.getLsbD m then (if src.getLsbD k then acc ||| (1#n <<< m) else acc, k + 1) else (acc, k))
    (0#n, 0)).1

/-- `pext`: the bits of `src` at the set bits of `mask` (from the lowest up), packed into the low bits; every
other bit zero. -/
def _root_.BitVec.pext {n : Nat} (src mask : BitVec n) : BitVec n :=
  ((List.range n).foldl (fun (acc, k) m =>
    if mask.getLsbD m then (if src.getLsbD m then acc ||| (1#n <<< k) else acc, k + 1) else (acc, k))
    (0#n, 0)).1

/-- The bits of `x` in the reverse order (the SDM's `BIT_REFLECT`). -/
def _root_.BitVec.reflect {n : Nat} (x : BitVec n) : BitVec n :=
  (List.range n).foldl (fun acc i => if x.getLsbD i then acc ||| (1#n <<< (n - 1 - i)) else acc) 0#n

/-- The remainder of the polynomial `t` (bit `i` the coefficient of `x^i`) divided by the polynomial `poly`
of degree 32 over GF(2) (the SDM's `MOD2`): from the top bit down, `poly` shifted under each set bit of
degree 32 or more is subtracted (xored). -/
def _root_.BitVec.mod2 {m : Nat} (t : BitVec m) (poly : BitVec 33) : BitVec 32 :=
  ((List.range (m - 32)).foldl (fun t j =>
    let i := m - 1 - j
    if t.getLsbD i then t ^^^ (poly.setWidth m <<< (i - 32)) else t) t).setWidth 32

/-- The CRC32 instruction's step: the CRC-32C (Castagnoli) of the `k` bits of `x` continuing from `crc`, as
the SDM states it: `BIT_REFLECT(((BIT_REFLECT(x) << 32) ⊕ (BIT_REFLECT(crc) << k)) MOD2 11EDC6F41H)`. -/
def crc32c {k : Nat} (crc : BitVec 32) (x : BitVec k) : BitVec 32 :=
  let t : BitVec (k + 32) := (x.reflect.setWidth (k + 32) <<< 32) ^^^ (crc.reflect.setWidth (k + 32) <<< k)
  (t.mod2 0x11edc6f41#33).reflect

end Kraken.X64
