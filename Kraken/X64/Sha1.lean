-- Graken's own file (Apache License 2.0; see NOTICE), not from Kraken.
module

public import Kraken.X64.SIMD

@[expose] public section

/-!
# SHA-1

The operations of the SHA-1 instructions (`SHA1RNDS4`, `SHA1NEXTE`, `SHA1MSG1`, `SHA1MSG2`), as the SDM's
pseudocode states them (volume 2), with the functions and constants of FIPS 180-4, section 4.1.1 and 4.2.1.
Each instruction holds its words with the first one in the top dword (bits 127..96).
-/

namespace Kraken.X64

namespace Sha1

/-- The round function `f0` to `f3` of rounds `20t` to `20t + 19` (FIPS 180-4, 4.1.1): `Ch`, `Parity`,
`Maj`, `Parity`. -/
def f (t : Nat) (b c d : BitVec 32) : BitVec 32 :=
  match t with
  | 0 => (b &&& c) ^^^ (~~~b &&& d)
  | 2 => (b &&& c) ^^^ (b &&& d) ^^^ (c &&& d)
  | _ => b ^^^ c ^^^ d

/-- The round constant `K0` to `K3` (FIPS 180-4, 4.2.1). -/
def k (t : Nat) : BitVec 32 :=
  match t with
  | 0 => 0x5a827999#32 | 1 => 0x6ed9eba1#32 | 2 => 0x8f1bbcdc#32 | _ => 0xca62c1d6#32

/-- Four rounds (`SHA1RNDS4`): `abcd` holds A, B, C, D from the top dword down, `wv` the four message
words, the first with E already added (`W0E`), and the low two bits of `imm` pick the round function and
constant. The result holds the A, B, C, D after the four rounds. -/
def rnds4 (abcd wv : BitVec 128) (imm : BitVec 8) : BitVec 128 :=
  let t := imm.toNat % 4
  let (d, c, b, a) := abcd.toBitVec32x4
  let (w3, w2, w1, w0e) := wv.toBitVec32x4
  -- round 0: E is already in W0E
  let a1 := f t b c d + a.rotateLeft 5 + w0e + k t
  let (b1, c1, d1, e1) := (a, b.rotateLeft 30, c, d)
  let a2 := f t b1 c1 d1 + a1.rotateLeft 5 + w1 + e1 + k t
  let (b2, c2, d2, e2) := (a1, b1.rotateLeft 30, c1, d1)
  let a3 := f t b2 c2 d2 + a2.rotateLeft 5 + w2 + e2 + k t
  let (b3, c3, d3, e3) := (a2, b2.rotateLeft 30, c2, d2)
  let a4 := f t b3 c3 d3 + a3.rotateLeft 5 + w3 + e3 + k t
  let (b4, c4, d4) := (a3, b3.rotateLeft 30, c3)
  .ofBitVec32x4 (d4, c4, b4, a4)

/-- `SHA1NEXTE`: the E of four rounds later, `A ROL 30` for the A in the top dword of `s1`, added to the top
dword of `s2`; the other dwords of `s2` as they are. -/
def nexte (s1 s2 : BitVec 128) : BitVec 128 :=
  let (x0, x1, x2, x3) := s2.toBitVec32x4
  .ofBitVec32x4 (x0, x1, x2, x3 + (s1.lane 32 3).rotateLeft 30)

/-- `SHA1MSG1`: `s1` holds the words W0 to W3 and the top two dwords of `s2` W4 and W5, from the top down;
the result is `W2 ⊕ W0`, `W3 ⊕ W1`, `W4 ⊕ W2`, `W5 ⊕ W3`, from the top down. -/
def msg1 (s1 s2 : BitVec 128) : BitVec 128 :=
  let (w3, w2, w1, w0) := s1.toBitVec32x4
  let (_, _, w5, w4) := s2.toBitVec32x4
  .ofBitVec32x4 (w5 ^^^ w3, w4 ^^^ w2, w3 ^^^ w1, w2 ^^^ w0)

/-- `SHA1MSG2`: the low three dwords of `s2` are W13, W14, W15 (from the top down); the result is the next
four words W16 to W19, from the top down, each the dword of `s1` at its place xored with a word three
places back, rotated left by one: `W16 = (s1[127:96] ⊕ W13) ROL 1`, ..., `W19 = (s1[31:0] ⊕ W16) ROL 1`. -/
def msg2 (s1 s2 : BitVec 128) : BitVec 128 :=
  let (x0, x1, x2, x3) := s1.toBitVec32x4
  let (w15, w14, w13, _) := s2.toBitVec32x4
  let w16 := (x3 ^^^ w13).rotateLeft 1
  let w17 := (x2 ^^^ w14).rotateLeft 1
  let w18 := (x1 ^^^ w15).rotateLeft 1
  let w19 := (x0 ^^^ w16).rotateLeft 1
  .ofBitVec32x4 (w19, w18, w17, w16)

end Sha1

end Kraken.X64
