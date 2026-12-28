module

import Kraken.X64.Parser
meta import Kraken.X64.Parser
import Kraken.X64.PrintIntel
meta import Kraken.X64.PrintIntel

open Lean Meta Kraken.X64 Kraken.X64.Parser

#guard toString (ShiftCountExpr.cl) == "cl"
#guard toString (ShiftCountExpr.imm8 (.int64 3)) == "3"
#guard toString (ShiftCountExpr.imm8 (.int64 (-1))) == "-1"
#guard toString (ShiftCountExpr.imm8 (.label "L")) == "OFFSET L"
#guard toString (ShiftCountExpr.imm8 (.add (.label "L") (.int64 4))) == "OFFSET (L + 4)"
#guard toString (ShiftCountExpr.imm8 (.sub (.label "b") (.label "a"))) == "OFFSET (b - a)"

#guard (Operation.shl (w := .W64) (.reg .rbx) (.imm8 (.label "L"))).toStr == "shl rbx, OFFSET L"
#guard (Operation.shr (w := .W64) (.reg .rbx) (.imm8 (.sub (.label "b") (.label "a")))).toStr ==
  "shr rbx, OFFSET (b - a)"
#guard (Operation.sar (w := .W64) (.reg .rbx) (.imm8 (.int64 3))).toStr == "sar rbx, 3"
#guard (Operation.sar (w := .W64) (.reg .rbx) (.imm8 (.int64 (-1)))).toStr == "sar rbx, -1"
#guard (Operation.shld (w := .W64) (.reg .rbx) .rax (.imm8 (.label "L"))).toStr ==
  "shld rbx, rax, OFFSET L"
#guard (Operation.shrd (w := .W64) (.reg .rbx) .rax .cl).toStr == "shrd rbx, rax, cl"
#guard (Operation.rol (w := .W64) (.reg .rbx) (.imm8 (.label "L"))).toStr == "rol rbx, OFFSET L"
#guard (Operation.ror (w := .W64) (.reg .rbx) (.imm8 (.label "L"))).toStr == "ror rbx, OFFSET L"
#guard (Operation.rcl (w := .W64) (.reg .rbx) (.imm8 (.label "L"))).toStr == "rcl rbx, OFFSET L"
#guard (Operation.rcr (w := .W64) (.reg .rbx) (.imm8 (.label "L"))).toStr == "rcr rbx, OFFSET L"

#guard (Operation.rorx (w := .W64) .rbx (.reg .rax) (.label "L")).toStr ==
  "rorx rbx, rax, OFFSET L"
#guard (Operation.rorx (w := .W64) .rbx (.reg .rax) (.sub (.label "b") (.label "a"))).toStr ==
  "rorx rbx, rax, OFFSET (b - a)"
#guard (Operation.rorx (w := .W64) .rbx (.reg .rax) (.int64 7)).toStr == "rorx rbx, rax, 7"

#guard (AvxOperation.pshufd (w := .W128) (.avx (.xmm .mm6)) (.avx (.xmm .mm5)) (.label "L")).toStr ==
  "pshufd xmm6, xmm5, OFFSET L"
#guard (AvxOperation.pshufd (w := .W128) (.avx (.xmm .mm6)) (.avx (.xmm .mm5)) (.int64 0x1b)).toStr ==
  "pshufd xmm6, xmm5, 27"
#guard (AvxOperation.palignr (w := .W128) (.avx (.xmm .mm6)) (.avx (.xmm .mm5)) (.label "L")).toStr ==
  "palignr xmm6, xmm5, OFFSET L"
#guard (AvxOperation.pblendw (w := .W128) (.avx (.xmm .mm6)) (.avx (.xmm .mm5)) (.label "L")).toStr ==
  "pblendw xmm6, xmm5, OFFSET L"
#guard (AvxOperation.vpror .W32 (w := .W512) (.avx (.zmm .mm8)) (.avx (.zmm .mm7)) (.label "L")).toStr ==
  "vprord zmm8, zmm7, OFFSET L"
#guard (AvxOperation.vpsrl .W32 (w := .W128) (.avx (.xmm .mm10)) (.avx (.xmm .mm9)) (.imm8 (.label "L"))).toStr ==
  "vpsrld xmm10, xmm9, OFFSET L"
#guard (AvxOperation.vpsrl .W32 (w := .W128) (.avx (.xmm .mm10)) (.avx (.xmm .mm9)) (.imm8 (.int64 3))).toStr ==
  "vpsrld xmm10, xmm9, 3"
#guard (AvxOperation.vpsll .W64 (w := .W256) (.avx (.ymm .mm10)) (.avx (.ymm .mm9)) (.imm8 (.label "L"))).toStr ==
  "vpsllq ymm10, ymm9, OFFSET L"
#guard (AvxOperation.vpternlogd (w := .W512) (.avx (.zmm .mm13)) (.avx (.zmm .mm12)) (.avx (.zmm .mm11))
  (.label "L")).toStr == "vpternlogd zmm13, zmm12, zmm11, OFFSET L"
#guard (AvxOperation.vshufps (w := .W512) (.avx (.zmm .mm7)) (.avx (.zmm .mm6)) (.avx (.zmm .mm5))
  (.label "L")).toStr == "vshufps zmm7, zmm6, zmm5, OFFSET L"
#guard (AvxOperation.vinserti64x4 (w := .W512) (.avx (.zmm .mm16)) (.avx (.zmm .mm15)) (.avx (.ymm .mm14))
  (.label "L")).toStr == "vinserti64x4 zmm16, zmm15, ymm14, OFFSET L"

private def toIntel (s : String) : MetaM String := do
  let p ← Meta.parse s
  return "\n".intercalate (p.map toString)

run_meta do
  let cases : List (String × String) := [
    ("movq $L, %rax", "mov rax, OFFSET L"),
    ("movq $3, %rax", "mov rax, 3"),
    ("shlq $L, %rbx", "shl rbx, OFFSET L"),
    ("shrq $3, %rbx", "shr rbx, 3"),
    ("sarq %cl, %rbx", "sar rbx, cl"),
    ("shldq $L, %rax, %rbx", "shld rbx, rax, OFFSET L"),
    ("rolq $L, %rbx", "rol rbx, OFFSET L"),
    ("rorxq $L, %rax, %rbx", "rorx rbx, rax, OFFSET L"),
    ("rorxq $b-a, %rax, %rbx", "rorx rbx, rax, OFFSET (b - a)"),
    ("pshufd $L, %xmm5, %xmm6", "pshufd xmm6, xmm5, OFFSET L"),
    ("palignr $L, %xmm5, %xmm6", "palignr xmm6, xmm5, OFFSET L"),
    ("pblendw $L, %xmm5, %xmm6", "pblendw xmm6, xmm5, OFFSET L"),
    ("vprord $L, %zmm7, %zmm8", "vprord zmm8, zmm7, OFFSET L"),
    ("vpsrld $L, %xmm9, %xmm10", "vpsrld xmm10, xmm9, OFFSET L"),
    ("vpsllq $L, %ymm9, %ymm10", "vpsllq ymm10, ymm9, OFFSET L"),
    ("vpternlogd $L, %zmm11, %zmm12, %zmm13", "vpternlogd zmm13, zmm12, zmm11, OFFSET L"),
    ("vshufps $L, %zmm5, %zmm6, %zmm7", "vshufps zmm7, zmm6, zmm5, OFFSET L"),
    ("vinserti64x4 $L, %ymm14, %zmm15, %zmm16", "vinserti64x4 zmm16, zmm15, ymm14, OFFSET L"),
    ("pclmulqdq $L, %xmm5, %xmm6", "pclmulqdq xmm6, xmm5, OFFSET L"),
    ("pclmulqdq $0x10, (%rax), %xmm6", "pclmulqdq xmm6, XMMWORD PTR [rax+0], 16"),
    ("aeskeygenassist $1, %xmm9, %xmm10", "aeskeygenassist xmm10, xmm9, 1"),
    ("sha1rnds4 $L, (%rax), %xmm2", "sha1rnds4 xmm2, XMMWORD PTR [rax+0], OFFSET L"),
    ("gf2p8affineinvqb $99, %xmm4, %xmm5", "gf2p8affineinvqb xmm5, xmm4, 99"),
    ("andnl (%rsp), %ebx, %eax", "andn eax, ebx, DWORD PTR [rsp+0]"),
    ("bextrq %rcx, (%rsp), %rax", "bextr rax, QWORD PTR [rsp+0], rcx"),
    ("pdep %rcx, %rbx, %rax", "pdep rax, rbx, rcx"),
    ("blsmskl (%rsp), %eax", "blsmsk eax, DWORD PTR [rsp+0]"),
    ("crc32b (%rax), %rcx", "crc32 rcx, BYTE PTR [rax+0]"),
    ("crc32w %dx, %ecx", "crc32 ecx, dx"),
    ("pmovzxbw (%rax), %xmm3", "pmovzxbw xmm3, QWORD PTR [rax+0]"),
    ("pmovzxbq (%rax), %xmm3", "pmovzxbq xmm3, WORD PTR [rax+0]"),
    ("pmovsxwd %xmm5, %xmm6", "pmovsxwd xmm6, xmm5"),
    ("pextrb $5, %xmm1, (%rax)", "pextrb BYTE PTR [rax+0], xmm1, 5"),
    ("pextrw $3, %xmm2, %eax", "pextrw eax, xmm2, 3"),
    ("pinsrq $1, (%rax), %xmm8", "pinsrq xmm8, QWORD PTR [rax+0], 1"),
    ("pblendvb %xmm0, %xmm4, %xmm5", "pblendvb xmm5, xmm4, xmm0"),
    ("pslldq $4, %xmm5", "pslldq xmm5, 4"),
    ("movq %rax, %xmm5", "movq xmm5, rax"),
    ("movd (%rax), %xmm2", "movd xmm2, DWORD PTR [rax+0]"),
    ("movq %xmm8, (%rsp)", "movq QWORD PTR [rsp+0], xmm8"),
    ("movq %xmm9, %xmm10", "movq xmm10, xmm9"),
    ("vpsubb %xmm1, %xmm2, %xmm3", "vpsubb xmm3, xmm2, xmm1"),
    ("vpmovzxbw (%rax), %ymm3", "vpmovzxbw ymm3, XMMWORD PTR [rax+0]"),
    ("vpmovzxbq (%rax), %ymm3", "vpmovzxbq ymm3, DWORD PTR [rax+0]"),
    ("vpbroadcastd (%rax), %ymm1", "vpbroadcastd ymm1, DWORD PTR [rax+0]"),
    ("vpblendvb %xmm1, %xmm2, %xmm3, %xmm4", "vpblendvb xmm4, xmm3, xmm2, xmm1"),
    ("vpinsrw $2, (%rsp), %xmm6, %xmm7", "vpinsrw xmm7, xmm6, WORD PTR [rsp+0], 2"),
    ("vpextrq $1, %xmm4, %rdx", "vpextrq rdx, xmm4, 1"),
    ("vextracti128 $1, %ymm1, (%rax)", "vextracti128 XMMWORD PTR [rax+0], ymm1, 1"),
    ("vinserti128 $1, (%rax), %ymm2, %ymm3", "vinserti128 ymm3, ymm2, XMMWORD PTR [rax+0], 1"),
    ("vpermd %ymm1, %ymm2, %ymm3", "vpermd ymm3, ymm2, ymm1"),
    ("vpermq $L, %ymm1, %ymm2", "vpermq ymm2, ymm1, OFFSET L"),
    ("vpclmulqdq $L, %ymm1, %ymm2, %ymm3", "vpclmulqdq ymm3, ymm2, ymm1, OFFSET L"),
    ("vpsraw (%rax), %ymm6, %ymm7", "vpsraw ymm7, ymm6, XMMWORD PTR [rax+0]"),
    ("vpsllvq %ymm1, %ymm2, %ymm3", "vpsllvq ymm3, ymm2, ymm1")
  ]
  for (att, expected) in cases do
    let got ← toIntel att
    unless got == expected do
      throwError s!"{att}: expected '{expected}', got '{got}'"
