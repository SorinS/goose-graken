module

public import Kraken.X64.PrintATT

/-!
# The AT&T spelling of an instruction, in AsmRead's conventions

`attLine i` is the line an author of an AT&T file for AsmRead writes for the instruction `i`: Kraken's
AT&T syntax with the mnemonics of the allowed list (`tools/asmread/allowed-instructions.tsv`), which name
the operation width by a suffix everywhere (`leaq`, `cmovel`, `movzbl`, `tzcntq`, `shldq`, `bswapq`),
`retq`, `callq`, `movabsq` for a 64-bit immediate to a register that a sign-extended 32-bit field cannot
hold, and an index of scale 1 written without its scale (`(%rax,%rbx)`). Kraken's parser reads the line as
`i` again (`asm_text_nasm` checks it on every line), and AsmRead's own lexer, `checkInstr` and allowed list
judge it: the verdict on an instruction does not depend on the syntax it was written in.

It differs from Kraken's `Kraken.X64.ATT` printer, which writes `lea`, `cmove`, `ret`, `call`, `movsx`
and `(%rax,%rbx,1)`, only in those spellings, and uses its constants, registers and condition codes.
-/

@[expose] public section

namespace Graken.Nasm.ATT

open Kraken.X64 Kraken.X64.ATT

/-- An address, with an index of scale 1 written without its scale. -/
def addr (aw : Width) (a : AddrExpr) : String :=
  let disp := match a.base, a.disp with
    | some .rip, .sub e .after_current_instruction => const e
    | _, .int64 0 => ""
    | _, d => const d
  let base := match a.base with
    | some (.reg r) => reg (.low r aw)
    | some .rip => "%rip"
    | none => ""
  let idx := match a.base, a.idx with
    | some _, some ⟨r, .W8⟩ => s!",{reg (.low r aw)}"
    | _, some ⟨r, s⟩ => s!",{reg (.low r aw)},{s.bytes}"
    | _, none => ""
  if a.base.isNone && a.idx.isNone then const a.disp else s!"{disp}({base}{idx})"

def rm {w} (aw : Width) : RegOrMem w → String
  | .reg r => reg r
  | .mem a => addr aw a

def avxRm {w} (aw : Width) : AvxRegOrMem w → String
  | .avx r => avxReg r
  | .mem a => addr aw a

def operand {w} (aw : Width) : Operand w → String
  | .regOrMem x => rm aw x
  | .imm e => "$" ++ const e

def count : ShiftCountExpr → String
  | .cl => "%cl"
  | .imm8 e => "$" ++ const e

def avxCount (aw : Width) : AvxShiftCount → String
  | .regOrMem x => avxRm aw x
  | .imm8 e => "$" ++ const e

def target (aw : Width) : RelRegOrMem → String
  | .rel (.sub e .after_current_instruction) => const e
  | .rel e => const e
  | .reg r => reg r
  | .mem a => addr aw a

/-- A 64-bit immediate that the sign-extended 32-bit field of `movq` cannot hold. -/
def wideImm : ConstExpr → Bool
  | .int64 i => !(-(2 ^ 31 : Int) ≤ i.toInt && i.toInt < 2 ^ 31)
  | _ => false

def operation {w} (aw : Width) (op : Operation w) : String :=
  let s := suffix w
  let one (mn a : String) := s!"{mn}{s} {a}"
  let two (mn a b : String) := s!"{mn}{s} {a}, {b}"
  let three (mn a b c : String) := s!"{mn}{s} {a}, {b}, {c}"
  match op with
  | .mov d x@(.imm e) =>
    match w, d with
    | .W64, .reg _ => if wideImm e then s!"movabsq {operand aw x}, {rm aw d}" else two "mov" (operand aw x) (rm aw d)
    | _, _ => two "mov" (operand aw x) (rm aw d)
  | .mov d x => two "mov" (operand aw x) (rm aw d)
  | .movsx (w' := w') d x => s!"movs{suffix w'}{s} {rm aw x}, {rm aw d}"
  | .movzx (w' := w') d x => s!"movz{suffix w'}{s} {rm aw x}, {rm aw d}"
  | .push x => one "push" (operand aw x)
  | .pop d => one "pop" (rm aw d)
  | .movs rep => s!"{stringPrefix aw rep}movs{s}"
  | .stos rep => s!"{stringPrefix aw rep}stos{s}"
  | .setcc cc d => s!"set{cc} {rm aw d}"
  | .cmovcc cc d x => two s!"cmov{cc}" (rm aw x) (reg d)
  | .lea d a => two "lea" (addr aw a) (reg d)
  | .add d x => two "add" (operand aw x) (rm aw d)
  | .adc d x => two "adc" (operand aw x) (rm aw d)
  | .adcx d x => two "adcx" (rm aw x) (reg d)
  | .adox d x => two "adox" (rm aw x) (reg d)
  | .inc d => one "inc" (rm aw d)
  | .dec d => one "dec" (rm aw d)
  | .neg d => one "neg" (rm aw d)
  | .sub d x => two "sub" (operand aw x) (rm aw d)
  | .sbb d x => two "sbb" (operand aw x) (rm aw d)
  | .cmp a b => two "cmp" (operand aw b) (rm aw a)
  | .mul x => one "mul" (rm aw x)
  | .mulx hi lo x => three "mulx" (rm aw x) (reg lo) (reg hi)
  | .imul1 x => one "imul" (rm aw x)
  | .imul none a b => two "imul" (operand aw b) (rm aw a)
  | .imul (some d) a b => three "imul" (operand aw b) (rm aw a) (rm aw d)
  | .div x => one "div" (rm aw x)
  | .idiv x => one "idiv" (rm aw x)
  | .test a b => two "test" (operand aw b) (rm aw a)
  | .and d x => two "and" (operand aw x) (rm aw d)
  | .not d => one "not" (rm aw d)
  | .or d x => two "or" (operand aw x) (rm aw d)
  | .xor d x => two "xor" (operand aw x) (rm aw d)
  | .shl d c => two "shl" (count c) (rm aw d)
  | .shr d c => two "shr" (count c) (rm aw d)
  | .sar d c => two "sar" (count c) (rm aw d)
  | .shld d x c => three "shld" (count c) (reg x) (rm aw d)
  | .shrd d x c => three "shrd" (count c) (reg x) (rm aw d)
  | .rol d c => two "rol" (count c) (rm aw d)
  | .ror d c => two "ror" (count c) (rm aw d)
  | .rcl d c => two "rcl" (count c) (rm aw d)
  | .rcr d c => two "rcr" (count c) (rm aw d)
  | .bswap d => one "bswap" (reg d)
  | .tzcnt d x => two "tzcnt" (rm aw x) (reg d)
  | .lzcnt d x => two "lzcnt" (rm aw x) (reg d)
  | .bsf d x => two "bsf" (rm aw x) (reg d)
  | .bsr d x => two "bsr" (rm aw x) (reg d)
  | .popcnt d x => two "popcnt" (rm aw x) (reg d)
  | .bt a b => two "bt" (operand aw b) (rm aw a)
  | .bts d x => two "bts" (operand aw x) (rm aw d)
  | .btr d x => two "btr" (operand aw x) (rm aw d)
  | .btc d x => two "btc" (operand aw x) (rm aw d)
  | .xchg d x => two "xchg" (reg x) (rm aw d)
  | .rorx d x imm => three "rorx" ("$" ++ const imm) (rm aw x) (reg d)
  | .shlx d x c => three "shlx" (reg c) (rm aw x) (reg d)
  | .shrx d x c => three "shrx" (reg c) (rm aw x) (reg d)
  | .sarx d x c => three "sarx" (reg c) (rm aw x) (reg d)
  | .andn d a x => three "andn" (rm aw x) (reg a) (reg d)
  | .bextr d x c => three "bextr" (reg c) (rm aw x) (reg d)
  | .blsi d x => two "blsi" (rm aw x) (reg d)
  | .blsmsk d x => two "blsmsk" (rm aw x) (reg d)
  | .blsr d x => two "blsr" (rm aw x) (reg d)
  | .bzhi d x c => three "bzhi" (reg c) (rm aw x) (reg d)
  | .pdep d a x => three "pdep" (rm aw x) (reg a) (reg d)
  | .pext d a x => three "pext" (rm aw x) (reg a) (reg d)
  -- the suffix names the source's width
  | .crc32 (w' := w') d x => s!"crc32{suffix w'} {rm aw x}, {reg d}"
  | .cld => "cld"
  | .std => "std"
  | .jcc cc l => s!"j{cc} {l}"
  | .jrcxz l => match aw with | .W16 => s!"jcxz {l}" | .W32 => s!"jecxz {l}" | _ => s!"jrcxz {l}"
  | .loop cond l =>
    let sfx := match aw with | .W16 => "w" | .W32 => "l" | _ => ""
    s!"loop{cond.elim "" toString}{sfx} {l}"
  | .jmp t => s!"jmp {target aw t}"
  | .call t => s!"callq {target aw t}"
  | .ret => "retq"
  | .nop => "nop"
  | .prefetch h a => s!"prefetch{h} {addr aw a}"

def avxOperation {w} (aw : Width) (op : AvxOperation w) : String :=
  let two (mn : String) {w} (d x : AvxRegOrMem w) := s!"{mn} {avxRm aw x}, {avxRm aw d}"
  let three (mn : String) {w w'} (d : AvxRegOrMem w) (a : AvxRegOrMem w) (b : AvxRegOrMem w') :=
    s!"{mn} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  match op with
  | .movups d x => two "movups" d x
  | .vmovups d x => two "vmovups" d x
  | .movaps d x => two "movaps" d x
  | .vmovaps d x => two "vmovaps" d x
  | .vmovdqa d x => two "vmovdqa" d x
  | .subps d x => two "subps" d x
  | .addps d x => two "addps" d x
  | .movdqu d x => two "movdqu" d x
  | .movdqa d x => two "movdqa" d x
  | .padd n d x => two s!"padd{laneSuffix n}" d x
  | .pshufb d x => two "pshufb" d x
  | .pand d x => two "pand" d x
  | .pandn d x => two "pandn" d x
  | .por d x => two "por" d x
  | .pxor d x => two "pxor" d x
  | .psll n d c => s!"psll{laneSuffix n} {avxCount aw c}, {avxRm aw d}"
  | .psrl n d c => s!"psrl{laneSuffix n} {avxCount aw c}, {avxRm aw d}"
  | .punpckl n d x => two s!"punpckl{unpackSuffix n}" d x
  | .punpckh n d x => two s!"punpckh{unpackSuffix n}" d x
  | .pshufd d x i => s!"pshufd ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .palignr d x i => s!"palignr ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .pblendw d x i => s!"pblendw ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vmovdqu d x => two "vmovdqu" d x
  | .vmovIn n d x => s!"{vmovName n} {rm aw x}, {avxReg d}"
  | .vmovOut n d x => s!"{vmovName n} {avxReg x}, {rm aw d}"
  | .vmovq d x => s!"vmovq {avxReg x}, {avxReg d}"
  | .vzeroupper => "vzeroupper"
  | .sha256rnds2 d x => s!"sha256rnds2 %xmm0, {avxRm aw x}, {avxRm aw d}"
  | .sha256msg1 d x => two "sha256msg1" d x
  | .sha256msg2 d x => two "sha256msg2" d x
  | .vmovdqu32 d x => two "vmovdqu32" d x
  | .vmovdqa32 d x => two "vmovdqa32" d x
  | .vpadd n d a b => three s!"vpadd{laneSuffix n}" d a b
  | .vpror n d x i => s!"vpror{laneSuffix n} ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpternlogd d b c i => s!"vpternlogd ${const i}, {avxRm aw c}, {avxRm aw b}, {avxRm aw d}"
  | .vpshufb d a b => three "vpshufb" d a b
  | .vshufps d a b i => s!"vshufps ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpermi2 n d a b => three s!"vpermi2{laneSuffix n}" d a b
  | .vinserti64x4 d a b i => s!"vinserti64x4 ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpsll n d x c => s!"vpsll{laneSuffix n} {avxCount aw c}, {avxRm aw x}, {avxRm aw d}"
  | .vpsrl n d x c => s!"vpsrl{laneSuffix n} {avxCount aw c}, {avxRm aw x}, {avxRm aw d}"
  | .vpand d a b => three "vpand" d a b
  | .vpandn d a b => three "vpandn" d a b
  | .vpor d a b => three "vpor" d a b
  | .vpxor d a b => three "vpxor" d a b
  | .vpunpckl n d a b => three s!"vpunpckl{unpackSuffix n}" d a b
  | .vpunpckh n d a b => three s!"vpunpckh{unpackSuffix n}" d a b
  | .vperm2i128 d a b i => s!"vperm2i128 ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .pclmulqdq d x i => s!"pclmulqdq ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .aesenc d x => two "aesenc" d x
  | .aesenclast d x => two "aesenclast" d x
  | .aesdec d x => two "aesdec" d x
  | .aesdeclast d x => two "aesdeclast" d x
  | .aesimc d x => two "aesimc" d x
  | .aeskeygenassist d x i => s!"aeskeygenassist ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .sha1rnds4 d x i => s!"sha1rnds4 ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .sha1nexte d x => two "sha1nexte" d x
  | .sha1msg1 d x => two "sha1msg1" d x
  | .sha1msg2 d x => two "sha1msg2" d x
  | .gf2p8mulb d x => two "gf2p8mulb" d x
  | .gf2p8affineqb d x i => s!"gf2p8affineqb ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .gf2p8affineinvqb d x i => s!"gf2p8affineinvqb ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .psub n d x => two s!"psub{laneSuffix n}" d x
  | .pmull n d x => two s!"pmull{laneSuffix n}" d x
  | .pmulhw d x => two "pmulhw" d x
  | .pmuludq d x => two "pmuludq" d x
  | .pcmpeq n d x => two s!"pcmpeq{laneSuffix n}" d x
  | .pcmpgt n d x => two s!"pcmpgt{laneSuffix n}" d x
  | .pminu n d x => two s!"pminu{laneSuffix n}" d x
  | .pmins n d x => two s!"pmins{laneSuffix n}" d x
  | .pmaxu n d x => two s!"pmaxu{laneSuffix n}" d x
  | .pmaxs n d x => two s!"pmaxs{laneSuffix n}" d x
  | .packss n d x => two s!"packss{packSuffix n}" d x
  | .packus n d x => two s!"packus{packSuffix n}" d x
  | .psra n d c => s!"psra{laneSuffix n} {avxCount aw c}, {avxRm aw d}"
  | .pslldq d i => s!"pslldq ${const i}, {avxRm aw d}"
  | .psrldq d i => s!"psrldq ${const i}, {avxRm aw d}"
  | .pextr n d x i => s!"pextr{laneSuffix n} ${const i}, {avxReg x}, {rm aw d}"
  | .pinsr n d x i => s!"pinsr{laneSuffix n} ${const i}, {rm aw x}, {avxReg d}"
  | .pmovzx n m d x => s!"pmovzx{extendSuffix n m} {avxRm aw x}, {avxRm aw d}"
  | .pmovsx n m d x => s!"pmovsx{extendSuffix n m} {avxRm aw x}, {avxRm aw d}"
  | .ptest a b => two "ptest" a b
  | .pblendvb d x => s!"pblendvb %xmm0, {avxRm aw x}, {avxRm aw d}"
  | .pshufhw d x i => s!"pshufhw ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .pshuflw d x i => s!"pshuflw ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .movIn n d x => s!"{movName n} {rm aw x}, {avxReg d}"
  | .movOut n d x => s!"{movName n} {avxReg x}, {rm aw d}"
  | .movq d x => s!"movq {avxReg x}, {avxReg d}"
  | .vpsub n d a b => s!"vpsub{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpmull n d a b => s!"vpmull{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpmulhw d a b => s!"vpmulhw {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpmuludq d a b => s!"vpmuludq {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpcmpeq n d a b => s!"vpcmpeq{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpcmpgt n d a b => s!"vpcmpgt{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpminu n d a b => s!"vpminu{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpmins n d a b => s!"vpmins{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpmaxu n d a b => s!"vpmaxu{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpmaxs n d a b => s!"vpmaxs{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpackss n d a b => s!"vpackss{packSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpackus n d a b => s!"vpackus{packSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpsra n d x c => s!"vpsra{laneSuffix n} {avxCount aw c}, {avxRm aw x}, {avxRm aw d}"
  | .vpslldq d x i => s!"vpslldq ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpsrldq d x i => s!"vpsrldq ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpextr n d x i => s!"vpextr{laneSuffix n} ${const i}, {avxReg x}, {rm aw d}"
  | .vpinsr n d a x i => s!"vpinsr{laneSuffix n} ${const i}, {rm aw x}, {avxReg a}, {avxReg d}"
  | .vpmovzx n m d x => s!"vpmovzx{extendSuffix n m} {avxRm aw x}, {avxRm aw d}"
  | .vpmovsx n m d x => s!"vpmovsx{extendSuffix n m} {avxRm aw x}, {avxRm aw d}"
  | .vptest a b => s!"vptest {avxRm aw b}, {avxRm aw a}"
  | .vpblendvb d a b m => s!"vpblendvb {avxReg m}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpshufd d x i => s!"vpshufd ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpshufhw d x i => s!"vpshufhw ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpshuflw d x i => s!"vpshuflw ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpalignr d a b i => s!"vpalignr ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpblendw d a b i => s!"vpblendw ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vaesenc d a b => s!"vaesenc {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vaesenclast d a b => s!"vaesenclast {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vaesdec d a b => s!"vaesdec {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vaesdeclast d a b => s!"vaesdeclast {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vaesimc d x => s!"vaesimc {avxRm aw x}, {avxRm aw d}"
  | .vaeskeygenassist d x i => s!"vaeskeygenassist ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpclmulqdq d a b i => s!"vpclmulqdq ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vgf2p8mulb d a b => s!"vgf2p8mulb {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vgf2p8affineqb d a b i => s!"vgf2p8affineqb ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vgf2p8affineinvqb d a b i => s!"vgf2p8affineinvqb ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vperm n d a b => s!"vperm{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpermq d x i => s!"vpermq ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpbroadcast n d x => s!"vpbroadcast{laneSuffix n} {avxRm aw x}, {avxRm aw d}"
  | .vinserti128 d a b i => s!"vinserti128 ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vextracti128 d x i => s!"vextracti128 ${const i}, {avxReg x}, {avxRm aw d}"
  | .vpblendd d a b i => s!"vpblendd ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpsllv n d a b => s!"vpsllv{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpsrlv n d a b => s!"vpsrlv{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpsrav n d a b => s!"vpsrav{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"

/-- **The AT&T line of an instruction, in AsmRead's conventions.** -/
def attLine : Instr → String
  | .regular aw _ op => operation aw op
  | .avx aw _ op => avxOperation aw op

/-- The AT&T line of a data word, as AsmRead's conventions write it (`.byte`, `.short`, `.long`,
`.quad` with one number). -/
def dataLine (k : Nat) (c : ConstExpr) : String := s!"{dataWordDirective k} {const c}"

end Graken.Nasm.ATT
