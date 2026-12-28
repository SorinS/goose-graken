module

public import Kraken.X64.Syntax

/-!
# Maps over the constants of Kraken's syntax

`mapDirective f d` applies `f.c` to every constant of a directive (immediates, displacements, jump
targets, data words) and `f.l` to every label it names directly (the targets of `jcc`, `jrcxz`, `loop`
and label definitions). Graken's NASM tests use it to rename labels and to put addresses in place of
labels; `asm_text_nasm` to name the allowed-list form of an instruction whatever its labels are called.
-/

@[expose] public section

namespace Graken.Nasm

open Kraken.X64

/-- What to apply to constants and to bare labels. -/
structure ConstMap where
  c : ConstExpr → ConstExpr
  l : Label → Label

/-- The labels of a constant, renamed. -/
def cLabels (f : Label → Label) : ConstExpr → ConstExpr
  | .label l => .label (f l)
  | .add a b => .add (cLabels f a) (cLabels f b)
  | .sub a b => .sub (cLabels f a) (cLabels f b)
  | e => e

/-- Rename every label: in constants and bare. -/
def ConstMap.rename (f : Label → Label) : ConstMap := ⟨cLabels f, f⟩

def mAddr (f : ConstMap) (a : AddrExpr) : AddrExpr := { a with disp := f.c a.disp }

def mRM {w} (f : ConstMap) : RegOrMem w → RegOrMem w
  | .reg r => .reg r
  | .mem a => .mem (mAddr f a)

def mOpd {w} (f : ConstMap) : Operand w → Operand w
  | .regOrMem x => .regOrMem (mRM f x)
  | .imm v => .imm (f.c v)

def mRel (f : ConstMap) : RelRegOrMem → RelRegOrMem
  | .rel c => .rel (f.c c)
  | .reg r => .reg r
  | .mem a => .mem (mAddr f a)

def mCount (f : ConstMap) : ShiftCountExpr → ShiftCountExpr
  | .cl => .cl
  | .imm8 v => .imm8 (f.c v)

def mARM {w} (f : ConstMap) : AvxRegOrMem w → AvxRegOrMem w
  | .avx r => .avx r
  | .mem a => .mem (mAddr f a)

def mACount (f : ConstMap) : AvxShiftCount → AvxShiftCount
  | .regOrMem x => .regOrMem (mARM f x)
  | .imm8 v => .imm8 (f.c v)

def mOp {w} (f : ConstMap) (op : Operation w) : Operation w :=
  let rm {w'} (x : RegOrMem w') := mRM f x
  let o (x : Operand w) := mOpd f x
  let sc (x : ShiftCountExpr) := mCount f x
  match op with
  | .mov d s => .mov (rm d) (o s)
  | .movsx d s => .movsx (rm d) (rm s)
  | .movzx d s => .movzx (rm d) (rm s)
  | .push s => .push (o s)
  | .pop d => .pop (rm d)
  | .setcc cc d => .setcc cc (rm d)
  | .cmovcc cc d s => .cmovcc cc d (rm s)
  | .movs rep => .movs rep
  | .stos rep => .stos rep
  | .lea d a => .lea d (mAddr f a)
  | .add d s => .add (rm d) (o s)
  | .adc d s => .adc (rm d) (o s)
  | .adcx d s => .adcx d (rm s)
  | .adox d s => .adox d (rm s)
  | .inc d => .inc (rm d)
  | .dec d => .dec (rm d)
  | .neg d => .neg (rm d)
  | .sub d s => .sub (rm d) (o s)
  | .sbb d s => .sbb (rm d) (o s)
  | .cmp a b => .cmp (rm a) (o b)
  | .mul s => .mul (rm s)
  | .mulx hi lo s => .mulx hi lo (rm s)
  | .imul1 s => .imul1 (rm s)
  | .imul d a b => .imul (d.map rm) (rm a) (o b)
  | .div s => .div (rm s)
  | .idiv s => .idiv (rm s)
  | .test a b => .test (rm a) (o b)
  | .and d s => .and (rm d) (o s)
  | .not d => .not (rm d)
  | .or d s => .or (rm d) (o s)
  | .xor d s => .xor (rm d) (o s)
  | .shl d c => .shl (rm d) (sc c)
  | .shr d c => .shr (rm d) (sc c)
  | .sar d c => .sar (rm d) (sc c)
  | .shld d s c => .shld (rm d) s (sc c)
  | .shrd d s c => .shrd (rm d) s (sc c)
  | .rol d c => .rol (rm d) (sc c)
  | .ror d c => .ror (rm d) (sc c)
  | .rcl d c => .rcl (rm d) (sc c)
  | .rcr d c => .rcr (rm d) (sc c)
  | .bswap d => .bswap d
  | .tzcnt d s => .tzcnt d (rm s)
  | .lzcnt d s => .lzcnt d (rm s)
  | .bsf d s => .bsf d (rm s)
  | .bsr d s => .bsr d (rm s)
  | .popcnt d s => .popcnt d (rm s)
  | .bt a b => .bt (rm a) (o b)
  | .bts d s => .bts (rm d) (o s)
  | .btr d s => .btr (rm d) (o s)
  | .btc d s => .btc (rm d) (o s)
  | .xchg d s => .xchg (rm d) s
  | .rorx d s i => .rorx d (rm s) (f.c i)
  | .shlx d s c => .shlx d (rm s) c
  | .shrx d s c => .shrx d (rm s) c
  | .sarx d s c => .sarx d (rm s) c
  | .andn d a s => .andn d a (rm s)
  | .bextr d s c => .bextr d (rm s) c
  | .blsi d s => .blsi d (rm s)
  | .blsmsk d s => .blsmsk d (rm s)
  | .blsr d s => .blsr d (rm s)
  | .bzhi d s c => .bzhi d (rm s) c
  | .pdep d a s => .pdep d a (rm s)
  | .pext d a s => .pext d a (rm s)
  | .crc32 d s => .crc32 d (rm s)
  | .cld => .cld
  | .std => .std
  | .jcc cc l => .jcc cc (f.l l)
  | .jrcxz l => .jrcxz (f.l l)
  | .loop c l => .loop c (f.l l)
  | .jmp t => .jmp (mRel f t)
  | .call t => .call (mRel f t)
  | .ret => .ret
  | .nop => .nop
  | .prefetch h a => .prefetch h (mAddr f a)

def mAOp {w} (f : ConstMap) (op : AvxOperation w) : AvxOperation w :=
  let x {w'} (y : AvxRegOrMem w') := mARM f y
  let rm {w'} (y : RegOrMem w') := mRM f y
  let sc (y : AvxShiftCount) := mACount f y
  match op with
  | .movups d s => .movups (x d) (x s)
  | .vmovups d s => .vmovups (x d) (x s)
  | .movaps d s => .movaps (x d) (x s)
  | .vmovaps d s => .vmovaps (x d) (x s)
  | .vmovdqa d s => .vmovdqa (x d) (x s)
  | .subps d s => .subps (x d) (x s)
  | .addps d s => .addps (x d) (x s)
  | .movdqu d s => .movdqu (x d) (x s)
  | .movdqa d s => .movdqa (x d) (x s)
  | .padd n d s => .padd n (x d) (x s)
  | .pshufb d s => .pshufb (x d) (x s)
  | .pand d s => .pand (x d) (x s)
  | .pandn d s => .pandn (x d) (x s)
  | .por d s => .por (x d) (x s)
  | .pxor d s => .pxor (x d) (x s)
  | .psll n d c => .psll n (x d) (sc c)
  | .psrl n d c => .psrl n (x d) (sc c)
  | .punpckl n d s => .punpckl n (x d) (x s)
  | .punpckh n d s => .punpckh n (x d) (x s)
  | .pshufd d s i => .pshufd (x d) (x s) (f.c i)
  | .palignr d s i => .palignr (x d) (x s) (f.c i)
  | .pblendw d s i => .pblendw (x d) (x s) (f.c i)
  | .vmovdqu d s => .vmovdqu (x d) (x s)
  | .vmovIn n d s => .vmovIn n d (rm s)
  | .vmovOut n d s => .vmovOut n (rm d) s
  | .vmovq d s => .vmovq d s
  | .vzeroupper => .vzeroupper
  | .sha256rnds2 d s => .sha256rnds2 (x d) (x s)
  | .sha256msg1 d s => .sha256msg1 (x d) (x s)
  | .sha256msg2 d s => .sha256msg2 (x d) (x s)
  | .vmovdqu32 d s => .vmovdqu32 (x d) (x s)
  | .vmovdqa32 d s => .vmovdqa32 (x d) (x s)
  | .vpadd n d a b => .vpadd n (x d) (x a) (x b)
  | .vpror n d s i => .vpror n (x d) (x s) (f.c i)
  | .vpternlogd d b c i => .vpternlogd (x d) (x b) (x c) (f.c i)
  | .vpshufb d a b => .vpshufb (x d) (x a) (x b)
  | .vshufps d a b i => .vshufps (x d) (x a) (x b) (f.c i)
  | .vpermi2 n d a b => .vpermi2 n (x d) (x a) (x b)
  | .vinserti64x4 d a b i => .vinserti64x4 (x d) (x a) (x b) (f.c i)
  | .vpsll n d s c => .vpsll n (x d) (x s) (sc c)
  | .vpsrl n d s c => .vpsrl n (x d) (x s) (sc c)
  | .vpand d a b => .vpand (x d) (x a) (x b)
  | .vpandn d a b => .vpandn (x d) (x a) (x b)
  | .vpor d a b => .vpor (x d) (x a) (x b)
  | .vpxor d a b => .vpxor (x d) (x a) (x b)
  | .vpunpckl n d a b => .vpunpckl n (x d) (x a) (x b)
  | .vpunpckh n d a b => .vpunpckh n (x d) (x a) (x b)
  | .vperm2i128 d a b i => .vperm2i128 (x d) (x a) (x b) (f.c i)
  | .pclmulqdq d s i => .pclmulqdq (x d) (x s) (f.c i)
  | .aesenc d s => .aesenc (x d) (x s)
  | .aesenclast d s => .aesenclast (x d) (x s)
  | .aesdec d s => .aesdec (x d) (x s)
  | .aesdeclast d s => .aesdeclast (x d) (x s)
  | .aesimc d s => .aesimc (x d) (x s)
  | .aeskeygenassist d s i => .aeskeygenassist (x d) (x s) (f.c i)
  | .sha1rnds4 d s i => .sha1rnds4 (x d) (x s) (f.c i)
  | .sha1nexte d s => .sha1nexte (x d) (x s)
  | .sha1msg1 d s => .sha1msg1 (x d) (x s)
  | .sha1msg2 d s => .sha1msg2 (x d) (x s)
  | .gf2p8mulb d s => .gf2p8mulb (x d) (x s)
  | .gf2p8affineqb d s i => .gf2p8affineqb (x d) (x s) (f.c i)
  | .gf2p8affineinvqb d s i => .gf2p8affineinvqb (x d) (x s) (f.c i)
  | .psub n d s => .psub n (x d) (x s)
  | .pmull n d s => .pmull n (x d) (x s)
  | .pmulhw d s => .pmulhw (x d) (x s)
  | .pmuludq d s => .pmuludq (x d) (x s)
  | .pcmpeq n d s => .pcmpeq n (x d) (x s)
  | .pcmpgt n d s => .pcmpgt n (x d) (x s)
  | .pminu n d s => .pminu n (x d) (x s)
  | .pmins n d s => .pmins n (x d) (x s)
  | .pmaxu n d s => .pmaxu n (x d) (x s)
  | .pmaxs n d s => .pmaxs n (x d) (x s)
  | .packss n d s => .packss n (x d) (x s)
  | .packus n d s => .packus n (x d) (x s)
  | .psra n d c => .psra n (x d) (sc c)
  | .pslldq d i => .pslldq (x d) (f.c i)
  | .psrldq d i => .psrldq (x d) (f.c i)
  | .pextr n d s i => .pextr n (rm d) s (f.c i)
  | .pinsr n d s i => .pinsr n d (rm s) (f.c i)
  | .pmovzx n m d s => .pmovzx n m (x d) (x s)
  | .pmovsx n m d s => .pmovsx n m (x d) (x s)
  | .ptest a b => .ptest (x a) (x b)
  | .pblendvb d s => .pblendvb (x d) (x s)
  | .pshufhw d s i => .pshufhw (x d) (x s) (f.c i)
  | .pshuflw d s i => .pshuflw (x d) (x s) (f.c i)
  | .movIn n d s => .movIn n d (rm s)
  | .movOut n d s => .movOut n (rm d) s
  | .movq d s => .movq d s
  | .vpsub n d a b => .vpsub n (x d) (x a) (x b)
  | .vpmull n d a b => .vpmull n (x d) (x a) (x b)
  | .vpmulhw d a b => .vpmulhw (x d) (x a) (x b)
  | .vpmuludq d a b => .vpmuludq (x d) (x a) (x b)
  | .vpcmpeq n d a b => .vpcmpeq n (x d) (x a) (x b)
  | .vpcmpgt n d a b => .vpcmpgt n (x d) (x a) (x b)
  | .vpminu n d a b => .vpminu n (x d) (x a) (x b)
  | .vpmins n d a b => .vpmins n (x d) (x a) (x b)
  | .vpmaxu n d a b => .vpmaxu n (x d) (x a) (x b)
  | .vpmaxs n d a b => .vpmaxs n (x d) (x a) (x b)
  | .vpackss n d a b => .vpackss n (x d) (x a) (x b)
  | .vpackus n d a b => .vpackus n (x d) (x a) (x b)
  | .vpsra n d s c => .vpsra n (x d) (x s) (sc c)
  | .vpslldq d s i => .vpslldq (x d) (x s) (f.c i)
  | .vpsrldq d s i => .vpsrldq (x d) (x s) (f.c i)
  | .vpextr n d s i => .vpextr n (rm d) s (f.c i)
  | .vpinsr n d a s i => .vpinsr n d a (rm s) (f.c i)
  | .vpmovzx n m d s => .vpmovzx n m (x d) (x s)
  | .vpmovsx n m d s => .vpmovsx n m (x d) (x s)
  | .vptest a b => .vptest (x a) (x b)
  | .vpblendvb d a b m => .vpblendvb (x d) (x a) (x b) m
  | .vpshufd d s i => .vpshufd (x d) (x s) (f.c i)
  | .vpshufhw d s i => .vpshufhw (x d) (x s) (f.c i)
  | .vpshuflw d s i => .vpshuflw (x d) (x s) (f.c i)
  | .vpalignr d a b i => .vpalignr (x d) (x a) (x b) (f.c i)
  | .vpblendw d a b i => .vpblendw (x d) (x a) (x b) (f.c i)
  | .vaesenc d a b => .vaesenc (x d) (x a) (x b)
  | .vaesenclast d a b => .vaesenclast (x d) (x a) (x b)
  | .vaesdec d a b => .vaesdec (x d) (x a) (x b)
  | .vaesdeclast d a b => .vaesdeclast (x d) (x a) (x b)
  | .vaesimc d s => .vaesimc (x d) (x s)
  | .vaeskeygenassist d s i => .vaeskeygenassist (x d) (x s) (f.c i)
  | .vpclmulqdq d a b i => .vpclmulqdq (x d) (x a) (x b) (f.c i)
  | .vgf2p8mulb d a b => .vgf2p8mulb (x d) (x a) (x b)
  | .vgf2p8affineqb d a b i => .vgf2p8affineqb (x d) (x a) (x b) (f.c i)
  | .vgf2p8affineinvqb d a b i => .vgf2p8affineinvqb (x d) (x a) (x b) (f.c i)
  | .vperm n d a b => .vperm n (x d) (x a) (x b)
  | .vpermq d s i => .vpermq (x d) (x s) (f.c i)
  | .vpbroadcast n d s => .vpbroadcast n (x d) (x s)
  | .vinserti128 d a b i => .vinserti128 (x d) (x a) (x b) (f.c i)
  | .vextracti128 d s i => .vextracti128 (x d) s (f.c i)
  | .vpblendd d a b i => .vpblendd (x d) (x a) (x b) (f.c i)
  | .vpsllv n d a b => .vpsllv n (x d) (x a) (x b)
  | .vpsrlv n d a b => .vpsrlv n (x d) (x a) (x b)
  | .vpsrav n d a b => .vpsrav n (x d) (x a) (x b)

def mapInstr (f : ConstMap) : Instr → Instr
  | .regular aw w op => .regular aw w (mOp f op)
  | .avx aw w op => .avx aw w (mAOp f op)

def mapDirective (f : ConstMap) : Directive → Directive
  | .instr i => .instr (mapInstr f i)
  | .label l => .label (f.l l)
  | .word n e => .word n (f.c e)
  | d => d

end Graken.Nasm
