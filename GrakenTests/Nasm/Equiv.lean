module

import GrakenTests.Nasm.Support
meta import GrakenTests.Nasm.Support

/-!
# The NASM code reader against Kraken's AT&T parser

For each AT&T text below, Kraken's parser gives a program `p`; Kraken's Intel printer prints it, line by
line, and `nasmOfIntel` writes that in NASM syntax; Graken's reader must then give `p` again, exactly
(`Program` has decidable equality). Labels beginning with a dot are renamed first (`.L1` is `dot.L1`):
in NASM they would be local labels. The texts:

* one instance of every form of the allowed list in the states `allowed` and `meaning-not-stepped`
  (`tools/asmread/allowed-instructions.tsv`, Doppio's list);
* Kraken's printer corpus (`Kraken/X64/PrintATTTests.lean`, copied below: one line per constructor and
  operand form of Kraken's syntax), with its jump table also given a fill for `.align`;
* Kraken's hardware corpus, `Kraken/X64/Test/asm` and its `stack/` (the `.S` files the differential tests
  run on a processor);
* NASM spellings that Kraken's Intel printer does not write (aliases, nasm's numbers, local labels, ...).

Each run says what does not read the same and why; `#guard_msgs` pins it.
-/

open Lean Meta Kraken.X64 Graken.Nasm GrakenTests.Nasm

/-- What becomes of an AT&T text: `same`, or why not. -/
def check (att : String) (header : String := "default rel") : MetaM (String × String) := do
  let p ← try Kraken.X64.Parser.Meta.parse att catch e => return ("kraken-refuses", ← e.toMessageData.toString)
  let p := renameDots p
  let mut lines : Array String := #[]
  for d in p do
    match nasmOfIntel (toString d) with
    | .ok l => lines := lines.push l
    | .error why => return ("no-nasm", why)
  let text := header ++ "\n" ++ "\n".intercalate lines.toList
  match parseProgram text with
  | .error e => return ("reader-refuses", e)
  | .ok q => if q == p then return ("same", "") else return ("differ", s!"{lines}")

/-- The texts that do not read the same, with why, and the count of those that do. -/
def report (name : String) (texts : List (String × String)) : MetaM Unit := do
  let mut same := 0
  let mut others : Array String := #[]
  for (label, t) in texts do
    let (k, why) ← check t
    if k == "same" then same := same + 1 else others := others.push s!"  {k}: {label}: {why}"
  logInfo m!"{name}: {same} of {texts.length} read the same{String.join (others.toList.map ("\n" ++ ·))}"

/-- A text named by its first line. -/
def named (t : String) : String × String :=
  ((t.splitOn "\n").head! ++ (if (t.splitOn "\n").length > 1 then " ..." else ""), t)

/-- Kraken's corpus of `Kraken/X64/PrintATTTests.lean` (f354d1e3), copied unchanged but for the names. -/
def krakenJumpTable : String :=
  "sel:\n  cmpl $2, %edi\n  ja .Ldefault\n  movl %edi, %eax\n  leaq .LJTI0_0(%rip), %rcx\n  movslq (%rcx,%rax,4), %rax\n  addq %rcx, %rax\n  jmp %rax\n.Lcase0:\n  movl $10, %eax\n  ret\n.Lcase1:\n  movl $20, %eax\n  ret\n.Lcase2:\n  movl $30, %eax\n  ret\n.Ldefault:\n  xorl %eax, %eax\n  ret\n  .align 4\n.LJTI0_0:\n  .long .Lcase0 - .LJTI0_0\n  .long .Lcase1 - .LJTI0_0\n  .long .Lcase2 - .LJTI0_0\n"

/-- One line per `Operation`/`AvxOperation` constructor and operand form. -/
def krakenCorpus : List String := [
  -- data movement, all widths and operand kinds
  "movq $42, %rax", "movl $-1, %r9d", "movw %ax, %r15w", "movb %ah, %sil",
  "movabsq $0xFFFFFFFFFFFFFFFF, %rdx", "movq $-9223372036854775808, %rdx",
  "movq sym, %rax", "movq $sym+8, %rax", "movq sym-4(%rax), %rcx", "addq 16, %rax", "pushq sym",
  "movq 8(%rsp), %rax", "movq %rax, -16(%rbp,%rcx,8)",
  "movb $1, (%eax)", "movl %eax, 4(%r8d,%r9d,2)", "movq (%rax,%rbx), %rcx",
  "movq 8(%rip), %rax", "movsx %al, %ecx", "movzx %bx, %rdx", "movsbq %al, %rax",
  "movzwl %cx, %edx", "movsbl (%rsp), %ecx", "movzwq 8(%rax), %rdx", "movslq (%rax), %rbx",
  "movsxd %eax, %rbx", "pushq %rbx", "pushq $7", "pushw (%rsp)", "popq %rax", "popq 8(%rsp)",
  "sete %al", "setnz 3(%rsp)", "setb %dh", "setae %bl", "seta %cl", "setbe %al",
  "setl %al", "setle %al", "seto %al", "setno %al", "sets %al", "setns %al",
  "setp %al", "setnp %al", "setge %al", "setg %al",
  "cmovz %rax, %rbx", "cmovl (%rsp), %ecx", "cmovge %rax, %rbx", "cmovg (%rsp), %ecx",
  "movsb", "movsq", "rep movsb", "rep movsl", "stosw", "rep stosb", "rep stosq",
  "addr32 movsb", "addr32 rep movsq", "addr32 stosl", "addr32 rep stosw",
  -- arithmetic
  "leaq 8(%rax,%rbx,4), %rcx", "leal (%eax), %ecx", "lea sym(%rip), %rax",
  "leaq (,%rax,8), %rdx", "movq 16(,%rcx,4), %rax", "leal sym(,%ebx,2), %ecx",
  "addq $1, %rax", "addb %al, (%rsp)", "adcl (%rsp), %eax", "adcx %rax, %rbx",
  "adox (%rsp), %ecx", "incq %rax", "incb (%rsp)", "decw %ax", "negl %eax",
  "subq %rax, %rbx", "sbbb $1, %al", "cmpq $0, (%rsp)", "cmpl %eax, %ebx",
  "mulq %rbx", "mulb (%rsp)", "mulx %rax, %rbx, %rcx", "mulxl (%rsp), %eax, %ebx",
  "imulq %rbx", "imulw %ax, %bx", "imulq (%rsp), %rbx", "imulq $3, %rax, %rbx",
  "imull $-3, (%rsp), %eax",
  "divq %rbx", "div %ecx", "divw 8(%rsp)", "divb %ah", "idivq (%rsp)", "idiv %r8b", "idivl %eax",
  "idivw %dx",
  -- bitwise
  "testq $1, %rax", "testb %al, (%rsp)", "andq %rax, %rbx", "notq %rax",
  "orw $5, %ax", "xorl %eax, %eax",
  "shlq %rax", "shlq $3, %rax", "shlb %cl, (%rsp)", "salq $1, %rax",
  "shrw $2, %ax", "sarl %cl, %eax", "shldq $4, %rax, %rbx", "shrd %cl, %ax, (%rsp)",
  "rolq $1, %rax", "rorb %cl, %al", "rclq $1, %rax", "rcrl %cl, (%rsp)",
  "bswap %eax", "bswapq %rax",
  "tzcnt %rax, %rbx", "tzcntl (%rsp), %eax", "lzcnt %rcx, %rdx", "bsf %eax, %ecx", "bsr %eax, %ecx",
  "popcnt %rax, %rbx", "btq $3, %rax", "btl $3, (%rsp)", "btsq $3, %rax",
  "btsw $3, (%rsp)", "btrq $3, %rax", "btrw $3, (%rsp)", "btcq $3, %rax", "btcl %eax, (%rsp)",
  "bt $3, %al", "btsb $3, %al", "btrb $3, %al", "btcb $3, %al", "xchgq %rax, (%rsp)",
  "rorx $7, %rax, %rbx", "shlx %rcx, (%rsp), %rax", "shrx %ecx, %eax, %edx", "sarx %rcx, %rax, %rbx",
  -- flag control
  "cld", "std",
  -- control flow
  "foo:\n  jmp foo", "je foo", "jne .L1", "jb foo", "jae foo", "ja foo", "jbe foo",
  "jl foo", "jle foo", "jrcxz foo", "jecxz foo", "jcxz foo",
  "loop foo", "loope foo", "loopne foo", "loopl foo", "loopel foo", "loopnel foo",
  "loopw foo", "loopew foo", "loopnew foo",
  "call foo", "call %rax",
  "jmp %rax",
  "jmp 8(%rax)", "call (%rsp)", "ret", "nop", "nop 5", "nopl (%rax)", "nopw 0(%rax,%rax,1)",
  "nop %eax", ".align 16", ".align 16, 0x90", ".nop", ".nop 4", ".nops 5", ".nops 0",
  "a:\nb: ret\n\nc:",
  "prefetcht0 (%rax)", "prefetcht1 64(%rsi,%rcx,4)", "prefetcht2 (%eax)",
  "prefetchnta sym(%rip)", "prefetcht0 16(,%rdx,8)", "prefetchnta 4096",
  -- AVX
  "movups %xmm0, %xmm1", "vmovups (%rsp), %ymm2", "vmovups %zmm31, 64(%rsp)",
  "movaps %xmm3, %xmm4", "vmovaps %ymm0, %ymm1",
  "vmovdqa %ymm3, %ymm4", "vmovdqu (%rsp), %zmm6",
  "addps (%rax), %xmm5", "subps %xmm6, %xmm7",
  "movdqu (%rsp), %xmm0", "movdqa %xmm1, 16(%rsp)", "paddd (%rax), %xmm2", "pshufb %xmm3, %xmm4",
  "pshufd $0x1b, %xmm5, %xmm6", "palignr $8, (%rsp), %xmm7", "pblendw $0xf0, %xmm8, %xmm9",
  "vmovdqu (%rsp), %xmm0", "vmovdqu %ymm1, 32(%rsp)", "vmovdqu %ymm2, %ymm3",
  "vmovd %eax, %xmm4", "vmovd 4(%rsp), %xmm5", "vmovd %xmm6, %r9d", "vmovd %xmm7, (%rsp)",
  "vmovq %rax, %xmm8", "vmovq 8(%rsp), %xmm9", "vmovq %xmm10, %rbx", "vmovq %xmm11, (%rsp)",
  "vmovq %xmm12, %xmm13", "vzeroupper",
  "sha256rnds2 %xmm0, %xmm2, %xmm1", "sha256rnds2 (%rax), %xmm3", "sha256rnds2 %xmm0, %xmm4", "sha256msg1 %xmm4, %xmm5",
  "sha256msg2 16(%rsp), %xmm6",
  "vmovdqu32 (%rsp), %zmm0", "vmovdqa32 %zmm1, 64(%rsp)", "vpaddd %zmm2, %zmm3, %zmm4",
  "vpaddd (%rax), %ymm5, %ymm6", "vprord $7, %zmm7, %zmm8", "vpsrld $3, %xmm9, %xmm10",
  "vpternlogd $0xca, %zmm11, %zmm12, %zmm13", "vpternlogd $0x96, 64(%rsp), %zmm14, %zmm31",
  "vpshufb %zmm0, %zmm1, %zmm2", "vpshufb (%rax), %ymm3, %ymm4", "vshufps $0x44, %zmm5, %zmm6, %zmm7",
  "vshufps $0xdd, 64(%rsp), %xmm8, %xmm9", "vpermi2q %zmm10, %zmm11, %zmm12", "vpermi2d (%rsp), %zmm13, %zmm24",
  "vinserti64x4 $1, %ymm14, %zmm15, %zmm16", "vinserti64x4 $0, 32(%rsp), %zmm17, %zmm18",
  "vpslld $3, %xmm1, %xmm2", "vpslld $10, (%rsp), %ymm3", "vpslld $31, %zmm4, %zmm5",
  "vpsllw $3, %xmm1, %xmm2", "vpsllq $63, (%rsp), %zmm3", "vpslld %xmm1, %ymm2, %ymm3",
  "vpsllq (%rax), %zmm4, %zmm5",
  "vpsrlw $3, %xmm1, %xmm2", "vpsrlq $63, (%rsp), %zmm3", "vpsrld %xmm1, %ymm2, %ymm3",
  "vpsrlq (%rax), %zmm4, %zmm5",
  "vprorq $7, %zmm7, %zmm8", "vprorq $63, (%rsp), %ymm9",
  "paddb (%rax), %xmm2", "paddw %xmm3, %xmm4", "paddq %xmm5, %xmm6",
  "vpaddb %ymm1, %ymm2, %ymm3", "vpaddw (%rax), %zmm4, %zmm5", "vpaddq %xmm6, %xmm7, %xmm8",
  "vpermi2w %zmm1, %zmm2, %zmm3", "vpermi2b (%rax), %ymm4, %ymm5",
  "pand (%rax), %xmm2", "pandn %xmm3, %xmm4", "por 16(%rsp), %xmm5", "pxor %xmm0, %xmm1",
  "pslld $3, %xmm1", "psllq %xmm2, %xmm3", "psllw (%rax), %xmm4", "psrld $31, %xmm5",
  "psrlw %xmm6, %xmm7", "psrlq 16(%rsp), %xmm8",
  "vmovdqa (%rsp), %xmm0", "vmovdqa %ymm1, 32(%rsp)", "vmovdqa %ymm2, %ymm3",
  "vpand %xmm0, %xmm1, %xmm2", "vpandn (%rax), %ymm3, %ymm4", "vpor %ymm5, %ymm6, %ymm7",
  "vpxor 32(%rsp), %xmm8, %xmm15",
  "punpcklbw %xmm1, %xmm2", "punpcklwd (%rax), %xmm3", "punpckldq %xmm4, %xmm5",
  "punpcklqdq 16(%rsp), %xmm6", "punpckhbw (%rax), %xmm7", "punpckhwd %xmm8, %xmm9",
  "punpckhdq 16(%rsp), %xmm10", "punpckhqdq %xmm11, %xmm12",
  "vpunpcklbw %xmm1, %xmm2, %xmm3", "vpunpcklwd (%rax), %ymm4, %ymm5", "vpunpckldq %zmm6, %zmm7, %zmm8",
  "vpunpcklqdq 32(%rsp), %ymm9, %ymm10", "vpunpckhbw %zmm1, %zmm2, %zmm3", "vpunpckhwd %ymm4, %ymm5, %ymm6",
  "vpunpckhdq (%rax), %xmm7, %xmm8", "vpunpckhqdq %ymm9, %ymm10, %ymm11",
  "vperm2i128 $0x20, %ymm1, %ymm2, %ymm3", "vperm2i128 $0x31, (%rax), %ymm4, %ymm5",
  -- data words: a label, a difference of labels, a literal
  ".short sym", "a:\nb:\n  .short b - a", ".short 7",
  ".long sym", "a:\nb:\n  .long b-a", ".long -1",
  ".quad sym", "a:\nb:\n  .quad b-a", ".quad 0xFFFFFFFFFFFFFFFF", ".quad sym+8",
  "movq $b-a, %rax",
  -- a jump table: clang -O2 output for a three-case switch
  krakenJumpTable
]


/-- Kraken's jump table with a fill for its `.align` (NASM's `align` always fills). -/
def jumpTableFilled : String := krakenJumpTable.replace "  .align 4\n" "  .align 4, 0x90\n"

/-- The allowed list's rows in the states `allowed` and `meaning-not-stepped`, one AT&T instance each
(`instanceOf`); the rows of no instance Kraken's parser takes are named. -/
def allowedTexts : IO (List String × List String) := do
  let tsv ← IO.FS.readFile "tools/asmread/allowed-instructions.tsv"
  let mut texts : Array String := #[]
  let mut none_ : Array String := #[]
  for (mn, ops, st) in tsvRows tsv do
    unless st == "allowed" || st == "meaning-not-stepped" do continue
    match instanceOf mn ops with
    | some t => texts := texts.push t
    | none => none_ := none_.push s!"{mn} {ops}"
  return (texts.toList, none_.toList)

/--
info: no AT&T instance: [jmpq *r64, jmpq *m64, callq *r64, callq *m64, .align imm]
---
info: allowed list: 1525 of 1525 read the same
-/
#guard_msgs in
run_meta do
  let (texts, none_) ← allowedTexts
  logInfo m!"no AT&T instance: {none_}"
  report "allowed list" (texts.map named)

/--
info: Kraken's printer corpus: 290 of 306 read the same
  reader-refuses: movb %ah, %sil: line 2: a high-byte register (ah, bh, ch, dh) cannot stand where a REX prefix is needed (r8..r15, spl, bpl, sil, dil, a 64-bit operation)
  no-nasm: movq 8(%rip), %rax: a numeric RIP-relative displacement: nasm has no rip register, and [rel n] is absolute
  reader-refuses: bt $3, %al: line 2: 'bt' has no 8-bit form
  reader-refuses: btsb $3, %al: line 2: 'bts' has no 8-bit form
  reader-refuses: btrb $3, %al: line 2: 'btr' has no 8-bit form
  reader-refuses: btcb $3, %al: line 2: 'btc' has no 8-bit form
  no-nasm: jcxz foo: jcxz (a 16-bit address) does not exist in 64-bit mode
  no-nasm: loopw foo: a 16-bit address (addr16) does not exist in 64-bit mode
  no-nasm: loopew foo: a 16-bit address (addr16) does not exist in 64-bit mode
  no-nasm: loopnew foo: a 16-bit address (addr16) does not exist in 64-bit mode
  no-nasm: .align 16: .align with no fill: GNU fills code with multi-byte nops, nasm's align does not
  no-nasm: .nop: '.nop' is a GNU directive with no NASM spelling
  no-nasm: .nop 4: '.nop 4' is a GNU directive with no NASM spelling
  no-nasm: .nops 5: '.nops 5' is a GNU directive with no NASM spelling
  no-nasm: .nops 0: '.nops 0' is a GNU directive with no NASM spelling
  no-nasm: sel: ...: .align with no fill: GNU fills code with multi-byte nops, nasm's align does not
-/
#guard_msgs in
run_meta report "Kraken's printer corpus" ((krakenCorpus ++ [jumpTableFilled]).map named)

/-- Kraken's hardware corpus: each file's name and text. -/
def corpusTexts : IO (List (String × String)) := do
  let mut out : Array (String × String) := #[]
  for dir in ["Kraken/X64/Test/asm", "Kraken/X64/Test/asm/stack"] do
    for f in ← System.FilePath.readDir dir do
      if f.path.extension == some "S" then
        out := out.push (f.path.toString, Kraken.Parser.stripDirectives (← IO.FS.readFile f.path))
  return (out.qsort (·.1 < ·.1)).toList

/--
info: Kraken's hardware corpus: 188 of 191 read the same
  reader-refuses: Kraken/X64/Test/asm/test_addb_imm_truncate.S: line 2: the immediate 65280 does not fit 8 bits
  no-nasm: Kraken/X64/Test/asm/test_rip_offset.S: a numeric RIP-relative displacement: nasm has no rip register, and [rel n] is absolute
  reader-refuses: Kraken/X64/Test/asm/test_vpmovx_zmm.S: line 16: 'vpmovzxbw' (VEX only) takes xmm0..xmm15 and ymm0..ymm15, not zmm0
-/
#guard_msgs in
run_meta do report "Kraken's hardware corpus" (← corpusTexts)

/-- NASM spellings Kraken's Intel printer does not write, each against Kraken's reading of an AT&T line
(after the header, `default rel` unless it says otherwise). -/
def spellings : List (String × String × String) := [
  ("movq %rdx, %rax", "MOV RAX, RDX", ""),
  ("addq $16, %rax", "add rax, 0x10", ""), ("addq $16, %rax", "add rax, 10h", ""),
  ("addq $16, %rax", "add rax, 0b1_0000", ""), ("addq $16, %rax", "add rax, 20q", ""),
  ("addq $16, %rax", "add rax, 0o20", ""), ("addq $16, %rax", "add rax, 2*8", ""),
  ("addq $16, %rax", "add rax, (1 << 4)", ""), ("addq $20, %rax", "add rax, 020", ""),
  ("addq $-1, %rax", "add rax, ~0", ""), ("addq $-3, %rax", "add rax, -7//2", ""),
  ("movl $0x6261, %eax", "mov eax, 'ab'", ""), ("movl $11, %eax", "mov eax, 0bh", ""),
  ("movq 8(%rsp), %rax", "mov rax, [rsp+8]", ""), ("movq 8(%rsp), %rax", "mov rax, [8+rsp]", ""),
  ("movq 8(%rsp), %rax", "mov rax, qword [rsp + 8]", ""),
  ("leaq 8(%rax,%rbx,4), %rcx", "lea rcx, [4*rbx+rax+8]", ""),
  ("leaq 8(%rax,%rbx,4), %rcx", "lea rcx, [rbx*4+rax+8]", ""),
  ("leaq (%rbx,%rax), %rcx", "lea rcx, [rbx+rax]", ""), ("leaq (%rbx,%rax), %rcx", "lea rcx, [rax*1+rbx]", ""),
  ("leaq (,%rax,2), %rcx", "lea rcx, [rax*2]", ""), ("leaq (,%rax,2), %rcx", "lea rcx, [nosplit rax*2]", ""),
  ("leaq sym(%rip), %rax", "lea rax, [sym]", ""), ("leaq sym(%rip), %rax", "lea rax, [rel sym]", "default abs"),
  ("leaq sym+8(%rip), %rax", "lea rax, [sym+8]", ""), ("leaq sym-8(%rip), %rax", "lea rax, [rel sym-8]", ""),
  ("movq sym, %rax", "mov rax, [abs sym]", ""), ("movq sym, %rax", "mov rax, [sym]", "default abs"),
  ("movq sym(%rax), %rcx", "mov rcx, [rax+sym]", ""), ("leal (%eax,%ebx,2), %ecx", "lea ecx, [eax+ebx*2]", ""),
  ("imulq $3, %rax", "imul rax, 3", ""), ("imulq $3, %rax, %rbx", "imul rbx, rax, 3", ""),
  ("testq %rax, (%rdi)", "test [rdi], rax", ""), ("testq (%rdi), %rax", "test rax, [rdi]", ""),
  ("xchgq %rax, (%rdi)", "xchg [rdi], rax", ""), ("xchgq %rax, (%rdi)", "xchg rax, [rdi]", ""),
  ("xchgq %rcx, %rbx", "xchg rbx, rcx", ""),
  ("je L", "jz L", ""), ("jne L", "jnz L", ""), ("jb L", "jc L", ""), ("jb L", "jnae L", ""),
  ("ja L", "jnbe L", ""), ("jge L", "jnl L", ""), ("jp L", "jpe L", ""), ("jnp L", "jpo L", ""),
  ("jmp L", "jmp short L", ""), ("jmp L", "jmp near L", ""), ("je L", "je near L", ""), ("call L", "call near L", ""),
  ("jmp %rax", "jmp rax", ""), ("jmp 8(%rax)", "jmp [rax+8]", ""), ("call (%rsp)", "call qword [rsp]", ""),
  ("cmovel %eax, %ebx", "cmovz ebx, eax", ""), ("sete %al", "setz al", ""),
  ("setb (%rax)", "setc byte [rax]", ""), ("sete (%rax)", "sete [rax]", ""),
  ("shlq $1, %rax", "sal rax, 1", ""), ("shlq %rax", "shl rax, 1", ""), ("shlq %cl, %rax", "shl rax, cl", ""),
  ("loope L", "loopz L", ""), ("loopne L", "loopnz L", ""), ("loopl L", "a32 loop L", ""),
  ("loopl L", "loop L, ecx", ""), ("loop L", "loop L, rcx", ""),
  ("addr32 rep movsb", "a32 rep movsb", ""), ("movsl", "movsd", ""), ("rep stosq", "rep stosq", ""),
  ("nopl (%rax)", "nop dword [rax]", ""), ("nop %eax", "nop eax", ""),
  ("pushw $7", "push word 7", ""), ("pushq $7", "push qword 7", ""),
  ("pushq (%rsp)", "push qword [rsp]", ""), ("pushw (%rsp)", "push word [rsp]", ""),
  ("sha256rnds2 %xmm0, %xmm2, %xmm1", "sha256rnds2 xmm1, xmm2", ""),
  ("movzbl %ah, %eax", "movzx eax, ah", ""), ("movslq (%rax), %rbx", "movsx rbx, dword [rax]", ""),
  ("movabsq $0x123456789, %rax", "mov rax, strict qword 0x123456789", ""),
  ("movq $1, %rax", "mov rax, 1", ""), ("movq $1, %rax", "mov rax, strict qword 1", ""),
  ("movq $1, %rax", "mov rax, strict dword 1", ""),
  ("prefetcht0 (%rax)", "prefetcht0 [rax]", ""), ("prefetcht0 (%rax)", "prefetcht0 byte [rax]", ""),
  ("vmovdqu (%rsp), %zmm6", "vmovdqu64 zmm6, [rsp]", ""), ("vmovdqu (%rsp), %zmm6", "vmovdqu8 zmm6, [rsp]", ""),
  ("vpsllq (%rax), %zmm4, %zmm5", "vpsllq zmm5, zmm4, oword [rax]", ""),
  ("vmovd 4(%rsp), %xmm5", "vmovd xmm5, dword [rsp+4]", ""),
  (".long 5", "dd 5", ""), (".quad sym+8", "dq sym + 8", ""), (".short 7", "dw 7", ""),
  (".long 5\n.long 6", "dd 5, 6", ""), (".long 0x6261", "dd 'ab'", ""),
  (".align 16, 0", "align 16, db 0", ""), (".align 16, 144", "align 16", ""), (".align 16, 144", "align 16, nop", ""),
  ("f:\nf.x:\n  jne f.x\n  leaq f.x(%rip), %rax", "f:\n.x:\n  jne .x\n  lea rax, [.x]", ""),
  ("f:\nf.x:\ng:\ng.x:\n  jmp f.x", "f:\n.x:\ng:\n.x:\n  jmp f.x", ""),
  ("a:\nb:\n  .quad b - a\n  movq $b-a, %rax", "a:\nb: dq b - a\n  mov rax, b - a", "")]

/--
info: NASM spellings: 98 of 98 read as Kraken reads the AT&T
-/
#guard_msgs in
run_meta do
  let mut bad : Array String := #[]
  for (att, nasm, hdr) in spellings do
    let p ← Kraken.X64.Parser.Meta.parse att
    let hdr := if hdr == "" then "default rel" else hdr
    match parseProgram (hdr ++ "\n" ++ nasm) with
    | .ok q => unless q == p do bad := bad.push s!"{nasm}: {repr q}, not {repr p}"
    | .error e => bad := bad.push s!"{nasm}: {e}"
  -- `db` has no AT&T line in Kraken's parser: AsmRead reads `.byte v` as this directive
  match parseProgram "db 5, -1, 'ab'" with
  | .ok q => unless q == [.word 1 (.int64 5), .word 1 (.int64 (-1)), .word 1 (.int64 97), .word 1 (.int64 98)] do
      bad := bad.push s!"db: {repr q}"
  | .error e => bad := bad.push s!"db: {e}"
  logInfo m!"NASM spellings: {spellings.length + 1 - bad.size} of {spellings.length + 1} read as Kraken reads the AT&T{String.join (bad.toList.map ("\n" ++ ·))}"
