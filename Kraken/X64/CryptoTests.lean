-- Graken's own file (Apache License 2.0; see NOTICE), not from Kraken.
module

import Kraken.X64.Semantics
meta import Kraken.X64.Semantics

open Kraken (Labels)
open Kraken.X64

/-!
# The crypto instructions against published values

Concrete evaluations of the semantics of the instructions crypto code uses, against values that do not come
from Kraken: the examples of the Intel white papers and the test vectors of the standards. The hardware
corpus (`Kraken/X64/Test/asm`) checks the same instructions against a processor.
-/

/-- Run one vector instruction on `s` at 64-bit addresses, without labels. -/
private def runAvx {w} (op : AvxOperation w) (s : MachineData) : Option MachineData :=
  let : Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  match op.interp ⟨0, 1⟩ s (fun s => .done ⟨s, 1⟩) with
  | .done st => some st.data
  | _ => none

/-- The low 128 bits of vector register `r`. -/
private def xmm (s : MachineData) (r : RegMm) : BitVec 128 := (s.zmms.get512 r).setWidth 128

/-- A state with `a` in xmm1 and `b` in xmm2, and all ones above them in zmm1. -/
private def two (a b : BitVec 128) : MachineData :=
  { zmms := ({} : RegZmms).set512 .mm1 ((BitVec.allOnes 512).replaceLow a) |>.set512 .mm2 (b.setWidth 512) }

/-! ## Carry-less multiplication

The operands of the example in Intel's white paper "Intel Carry-Less Multiplication Instruction and its Usage
for Computing the GCM Mode" (Gueron and Kounavis, revision 2.02), one product for each value of the immediate:
bit 0 picks the quadword of the destination, bit 4 that of the source. -/

private def clA : BitVec 128 := 0x7b5b54657374566563746f725d53475d#128
private def clB : BitVec 128 := 0x48692853686179295b477565726f6e5d#128

#guard clA.clmulQwords clB 0x00#8 == 0x1d4d84c85c3440c0929633d5d36f0451#128
#guard clA.clmulQwords clB 0x01#8 == 0x1a2bf6db3a30862fbabf262df4b7d5c9#128
#guard clA.clmulQwords clB 0x10#8 == 0x1bd17c8d556ab5a17fa540ac2a281315#128
#guard clA.clmulQwords clB 0x11#8 == 0x1d1e1f2c592e7c45d66ee03e410fd4ed#128

-- x^63 * x^63 = x^126: the top bit of a product is always clear.
#guard (BitVec.clmul (1#64 <<< 63) (1#64 <<< 63)) == (1#128 <<< 126)
-- (x + 1)^2 = x^2 + 1 over GF(2).
#guard BitVec.clmul 3#64 3#64 == 5#128

-- Through the instruction: the legacy form keeps the bits above 128, and each 16-byte block of a
-- ymm operand is a product of its own.
#guard (runAvx (w := .W128) (.pclmulqdq (.avx (.xmm .mm1)) (.avx (.xmm .mm2)) (.int64 0x11)) (two clA clB)).map
  (fun s => (xmm s .mm1, (s.zmms.get512 .mm1).extractLsb' 128 384)) ==
  some (0x1d1e1f2c592e7c45d66ee03e410fd4ed#128, BitVec.allOnes 384)
#guard BitVec.clmulQwords (w := 256) (clA ++ clB) (clB ++ clA) 0x01#8 ==
  (0x1a2bf6db3a30862fbabf262df4b7d5c9#128 ++ 0x1bd17c8d556ab5a17fa540ac2a281315#128)

/-! ## AES

FIPS 197 appendix C.1 (AES-128): the key schedule by `aeskeygenassist` as Intel's white paper "Advanced
Encryption Standard (AES) New Instructions Set" (Gueron, revision 3.0, figure 21) expands it, the cipher by
`pxor`, `aesenc` and `aesenclast`, and the equivalent inverse cipher by `aesdec` and `aesdeclast` with the
round keys through `aesimc`. A block is written as FIPS 197 writes it, its bytes in memory order. -/

/-- The block whose bytes in memory order the hex string gives (byte 0 in the low bits of the register). -/
private def blk (s : String) : BitVec 128 :=
  let ds := s.toList.filterMap fun c =>
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
  let bytes := (List.range 16).map fun i => 16 * ds[2 * i]! + ds[2 * i + 1]!
  BitVec.ofLanes 128 8 fun i => BitVec.ofNat 8 bytes[i]!

/-- The next round key of AES-128 from the last one and `aeskeygenassist`'s result: its top dword
(`RotWord(SubWord(w3)) ⊕ rcon`) xored into each word, each word then into the next. -/
private def nextKey (k : BitVec 128) (rcon : BitVec 8) : BitVec 128 :=
  let t := (Aes.keygenAssist k rcon).lane 32 3
  let (w0, w1, w2, w3) := k.toBitVec32x4
  let w0 := w0 ^^^ t; let w1 := w1 ^^^ w0; let w2 := w2 ^^^ w1; let w3 := w3 ^^^ w2
  .ofBitVec32x4 (w0, w1, w2, w3)

private def roundKeys (k : BitVec 128) : List (BitVec 128) :=
  ([0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36] : List (BitVec 8)).foldl
    (fun ks r => ks ++ [nextKey ks.getLast! r]) [k]

private def encrypt (ks : List (BitVec 128)) (pt : BitVec 128) : BitVec 128 :=
  Aes.encLast ((ks.drop 1).take 9 |>.foldl Aes.encRound (pt ^^^ ks[0]!)) ks[10]!

private def decrypt (ks : List (BitVec 128)) (ct : BitVec 128) : BitVec 128 :=
  Aes.decLast (((ks.drop 1).take 9).reverse.foldl (fun s k => Aes.decRound s (Aes.invMixColumns k))
    (ct ^^^ ks[10]!)) ks[0]!

private def key128 : BitVec 128 := blk "000102030405060708090a0b0c0d0e0f"

-- The S-box tables are FIPS 197's: the S-box is the affine transformation of the inverse in GF(2^8)
-- (FIPS 197, 5.1.1), which `gf2p8affineinvqb` computes with the matrix 0xf1e3c78f1f3e7cf8 and 0x63.
#guard (List.range 256).all fun x =>
  Gfni.affineByte 0xf1e3c78f1f3e7cf8#64 (Gfni.inverse (BitVec.ofNat 8 x)) 0x63#8 == Aes.sbox[x]! &&
  Aes.invSbox[(Aes.sbox[x]!).toNat]! == BitVec.ofNat 8 x
-- FIPS 197, 4.2: {57} • {83} = {c1}, {57} • {13} = {fe}.
#guard Aes.gmul 0x57#8 0x83#8 == 0xc1#8 && Aes.gmul 0x57#8 0x13#8 == 0xfe#8
-- FIPS 197, appendix A.1: the last round key of the expansion of 2b7e1516 28aed2a6 abf71588 09cf4f3c.
#guard (roundKeys (blk "2b7e151628aed2a6abf7158809cf4f3c"))[10]! == blk "d014f9a8c9ee2589e13f0cc8b6630ca6"
-- FIPS 197, appendix B: the start of round 2, from that of round 1 and the first round key.
#guard Aes.encRound (blk "193de3bea0f4e22b9ac68d2ae9f84808") (blk "a0fafe1788542cb123a339392a6c7605") ==
  blk "a49c7ff2689f352b6b5bea43026a5049"
-- FIPS 197, appendix C.1: AES-128 both ways.
#guard encrypt (roundKeys key128) (blk "00112233445566778899aabbccddeeff") == blk "69c4e0d86a7b0430d8cdb78070b4c55a"
#guard decrypt (roundKeys key128) (blk "69c4e0d86a7b0430d8cdb78070b4c55a") == blk "00112233445566778899aabbccddeeff"
-- The VAES form: a round on each block of its own.
#guard BitVec.blocks (w := 256) Aes.encRound (blk "193de3bea0f4e22b9ac68d2ae9f84808" ++ 0#128)
    (blk "a0fafe1788542cb123a339392a6c7605" ++ 0#128) ==
  (blk "a49c7ff2689f352b6b5bea43026a5049" ++ Aes.encRound 0#128 0#128)

/-! ## SHA-1

FIPS 180-4's example "abc" (one block): the message schedule by `sha1msg1`, `pxor` and `sha1msg2`, twenty groups
of four rounds by `sha1nexte` and `sha1rnds4`, as Intel's white paper "Intel SHA Extensions" (Gulley and
others, 2013) arranges them; the digest is FIPS 180-4's (appendix A.1 of FIPS 180-2). -/

/-- The words `w0 w1 w2 w3` as `sha1msg1` and the others hold them: `w0` in the top dword. -/
private def wv (w0 w1 w2 w3 : BitVec 32) : BitVec 128 := .ofBitVec32x4 (w3, w2, w1, w0)

/-- The SHA-1 digest of one block `ws` (sixteen words) from the state `h`. -/
private def sha1Block (h : List (BitVec 32)) (ws : List (BitVec 32)) : List (BitVec 32) :=
  let m0 := (List.range 4).map fun g => wv ws[4 * g]! ws[4 * g + 1]! ws[4 * g + 2]! ws[4 * g + 3]!
  let msgs := (List.range 16).foldl (fun ms _ =>
    let n := ms.length
    ms ++ [Sha1.msg2 (Sha1.msg1 ms[n - 4]! ms[n - 3]! ^^^ ms[n - 2]!) ms[n - 1]!]) m0
  let abcd0 := wv h[0]! h[1]! h[2]! h[3]!
  let e0 := wv h[4]! 0 0 0
  -- group 0: E added by hand (`paddd`); then E from the A of four rounds back (`sha1nexte`)
  let (abcd, prev) := (List.range 20).foldl (fun (abcd, prev) g =>
    let x := if g == 0 then BitVec.packedBinOp .W32 (· + ·) msgs[0]! e0 else Sha1.nexte prev msgs[g]!
    (Sha1.rnds4 abcd x (BitVec.ofNat 8 (g / 5)), abcd)) (abcd0, abcd0)
  let e := Sha1.nexte prev e0
  let abcd := BitVec.packedBinOp .W32 (· + ·) abcd abcd0
  [abcd.lane 32 3, abcd.lane 32 2, abcd.lane 32 1, abcd.lane 32 0, e.lane 32 3]

#guard sha1Block [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0]
    ([0x61626380] ++ List.replicate 14 0 ++ [0x18]) ==
  [0xa9993e36, 0x4706816a, 0xba3e2571, 0x7850c26c, 0x9cd0d89d]

/-! ## GFNI -/

-- The identity matrix leaves each byte, and the constant is added.
#guard (0x0123456789abcdef_fedcba9876543210#128).gf2p8affine
    (0x0102040810204080_0102040810204080#128) 0#8 false == 0x0123456789abcdef_fedcba9876543210#128
#guard (0x0123456789abcdef_fedcba9876543210#128).gf2p8affine
    (0x0102040810204080_0102040810204080#128) 0xff#8 false == ~~~0x0123456789abcdef_fedcba9876543210#128
-- With the AES matrix and of the inverses: the S-box, a byte at a time.
#guard (0x000000000000000000000000_53_00_10_ff#128).gf2p8affine
    (0xf1e3c78f1f3e7cf8_f1e3c78f1f3e7cf8#128) 0x63#8 true ==
  0x636363636363636363636363_ed_63_ca_16#128
-- Bytes multiply in GF(2^8) lane by lane.
#guard (0x57_57_02_00#32).gf2p8mul (0x83_13_80_ff#32) == 0xc1_fe_1b_00#32

/-! ## CRC32 -/

-- The check value of CRC-32C ("123456789", initial value and final xor all ones): e3069283.
#guard ~~~("123456789".toList.foldl (fun c ch => crc32c c (BitVec.ofNat 8 ch.toNat)) (BitVec.allOnes 32)) ==
  0xe3069283#32
-- Eight bytes at once are eight bytes one at a time, the lowest first.
#guard crc32c 0x12345678#32 (0x0807060504030201#64) ==
  ((List.range 8).foldl (fun c i => crc32c c (BitVec.ofNat 8 (i + 1))) 0x12345678#32)

/-! ## BMI1 and BMI2 -/

#guard (0b1011#16).pdep 0b1111_0000#16 == 0b1011_0000#16
#guard (0x0000_00ff#32).pdep 0xf0f0_0f0f#32 == 0x0000_0f0f#32
#guard (0x12345678#32).pext 0xf0f0_0f0f#32 == 0x1368#32
#guard (0xabcd#16).pext 0xff00#16 == 0xab#16
#guard (0x12345678#32).pext 0x0000_ffff#32 == 0x5678#32
-- Extracting by a mask and depositing by it again keeps the bits under the mask.
#guard ((0x12345678#32).pext 0xf0f0_0f0f#32).pdep 0xf0f0_0f0f#32 == 0x12345678#32 &&& 0xf0f0_0f0f#32

/-! ## The VEX forms

VAES and VPCLMULQDQ on ymm work on each 16-byte block alone; every VEX form clears the bits of its destination
register above the operation width. -/

/-- A state with `a` in ymm1 and `b` in ymm2, and all ones above ymm1 in zmm1. -/
private def twoY (a b : BitVec 256) : MachineData :=
  { zmms := ({} : RegZmms).set512 .mm1 ((BitVec.allOnes 512).replaceLow a) |>.set512 .mm2 (b.setWidth 512) }

-- `vpclmulqdq $0x01, %ymm2, %ymm1, %ymm1`: the white paper's products in both blocks; zmm1 cleared above.
#guard (runAvx (w := .W256) (.vpclmulqdq (.avx (.ymm .mm1)) (.avx (.ymm .mm1)) (.avx (.ymm .mm2)) (.int64 0x01))
    (twoY (clA ++ clB) (clB ++ clA))).map (·.zmms.get512 .mm1) ==
  some ((0x1a2bf6db3a30862fbabf262df4b7d5c9#128 ++ 0x1bd17c8d556ab5a17fa540ac2a281315#128).setWidth 512)
-- `vaesenc %ymm2, %ymm1, %ymm1`: FIPS 197 appendix B, rounds 1 and 2 at once (round 1 in the low block).
#guard (runAvx (w := .W256) (.vaesenc (.avx (.ymm .mm1)) (.avx (.ymm .mm1)) (.avx (.ymm .mm2)))
    (twoY (blk "a49c7ff2689f352b6b5bea43026a5049" ++ blk "193de3bea0f4e22b9ac68d2ae9f84808")
      (blk "f2c295f27a96b9435935807a7359f67f" ++ blk "a0fafe1788542cb123a339392a6c7605"))).map (·.zmms.get512 .mm1) ==
  some ((blk "aa8f5f0361dde3ef82d24ad26832469a" ++ blk "a49c7ff2689f352b6b5bea43026a5049").setWidth 512)
-- `vaeskeygenassist` and `vaesimc` (xmm only) clear zmm1 above 128 bits.
#guard (runAvx (w := .W128) (.vaeskeygenassist (.avx (.xmm .mm1)) (.avx (.xmm .mm1)) (.int64 1)) (two key128 0)).map
  (·.zmms.get512 .mm1) == some ((Aes.keygenAssist key128 1#8).setWidth 512)
#guard (runAvx (w := .W128) (.vaesimc (.avx (.xmm .mm1)) (.avx (.xmm .mm1))) (two key128 0)).map
  (·.zmms.get512 .mm1) == some ((Aes.invMixColumns key128).setWidth 512)
-- `vgf2p8affineinvqb $0x63` with the matrix 0xf1e3c78f1f3e7cf8 in every quadword is the S-box, on all 32 bytes.
#guard (runAvx (w := .W256) (.vgf2p8affineinvqb (.avx (.ymm .mm1)) (.avx (.ymm .mm1)) (.avx (.ymm .mm2)) (.int64 0x63))
    (twoY (BitVec.ofLanes 256 8 fun i => BitVec.ofNat 8 (7 * i + 3))
      (BitVec.ofLanes 256 64 fun _ => 0xf1e3c78f1f3e7cf8#64))).map (·.zmms.get512 .mm1) ==
  some ((BitVec.ofLanes 256 8 fun i => Aes.sbox[(7 * i + 3) % 256]!).setWidth 512)
