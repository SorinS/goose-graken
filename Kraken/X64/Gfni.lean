-- Graken's own file (Apache License 2.0; see NOTICE), not from Kraken.
module

public import Kraken.X64.Aes

@[expose] public section

/-!
# Galois field instructions (GFNI)

`GF2P8MULB`, `GF2P8AFFINEQB` and `GF2P8AFFINEINVQB`, as the SDM's pseudocode states them (volume 2): the field
is GF(2^8) modulo `x^8 + x^4 + x^3 + x + 1`, AES's (`Aes.gmul`).
-/

namespace Kraken.X64

namespace Gfni

/-- The multiplicative inverse of `x` in GF(2^8), and `0` for `0`: `x^254`, the product of `x^2`, `x^4`, ...,
`x^128` (`254 = 2 + 4 + ... + 128`). -/
def inverse (x : BitVec 8) : BitVec 8 :=
  ((List.range 7).foldl (fun (acc, p) _ => let p := Aes.gmul p p; (Aes.gmul acc p, p)) (1#8, x)).1

/-- The parity of a byte: `1` if an odd number of its bits are set. -/
def parity (x : BitVec 8) : Bool := (List.range 8).foldl (fun acc i => acc ^^ x.getLsbD i) false

/-- `affine_byte` of the SDM: bit `i` of the result is the parity of byte `7 - i` of the matrix `m` and `x`,
plus bit `i` of `imm`. -/
def affineByte (m : BitVec 64) (x imm : BitVec 8) : BitVec 8 :=
  BitVec.ofLanes 8 1 fun i => BitVec.ofBool (parity (m.lane 8 (7 - i) &&& x) ^^ imm.getLsbD i)

end Gfni

/-- Each byte of `a` times the same byte of `b` in GF(2^8) (`gf2p8mulb`). -/
def _root_.BitVec.gf2p8mul {w : Nat} (a b : BitVec w) : BitVec w :=
  BitVec.ofLanes w 8 fun j => Aes.gmul (a.lane 8 j) (b.lane 8 j)

/-- Each byte of `a` through the affine transformation of the quadword of `m` it lies in, plus `imm`
(`gf2p8affineqb`); with `inv`, each byte's inverse in GF(2^8) (`gf2p8affineinvqb`). -/
def _root_.BitVec.gf2p8affine {w : Nat} (a m : BitVec w) (imm : BitVec 8) (inv : Bool) : BitVec w :=
  BitVec.ofLanes w 8 fun j =>
    let x := a.lane 8 j
    Gfni.affineByte (m.lane 64 (j / 8)) (if inv then Gfni.inverse x else x) imm

end Kraken.X64
