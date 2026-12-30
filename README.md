# goose-graken

Graken is the Lean proof stack for verified x86-64 assembly in Goose:
Kraken's semantics of x86-64 and AArch64 assembly, Doppio's program logic
over it (X86WP), Doppio's reader of pinned assembly files (AsmRead), and
Doppio's x86-64 byte decoder and SHA-256, with a reader of NASM-syntax
assembly of Graken's own beside AsmRead's AT&T one, and the vector and crypto
instructions that crypto code uses (AES-NI, PCLMULQDQ, SHA, GFNI, the SSE and
AVX2 integer operations, BMI, ADX, CRC32) in every layer. Beside it, for the
AArch64 backend and proved NEON crypto kernels to come, it holds DeepMind's
AArch64 model and its `bv_kernel` tactic. It is an independent fork of
[Kraken](https://github.com/AeneasVerif/kraken), with those parts of
[Doppio](https://github.com/leanprover/doppio) and of DeepMind's
[code-verification](https://github.com/google-deepmind/code-verification),
copied with attribution (NOTICE). It does not track any of these projects,
and is not affiliated with or endorsed by any of them.

goose-goose emits x86-64 assembly, hiss translates the same Goose source to
Lean, and goose-lean's `asm/` proves that the emitted files meet hiss's
specifications, stepping through each file's own program in Kraken's
semantics with X86WP's rules. Graken is where those semantics, rules and
readers live, with the byte check (A5): the bytes of the proved functions in
a linked executable, decoded, against the files the proofs read, so that
neither the assembler nor the linker has to be trusted.

## Where it comes from

| From | Commit | What | Licence |
|---|---|---|---|
| Kraken, github.com/AeneasVerif/kraken | `f354d1e3` (2026-12-22) | all of it, at its paths | MIT, `LICENSES/Kraken-LICENSE` |
| Doppio, github.com/leanprover/doppio | `519cff1` (2026-12-24) | `X86WP/`, `AsmRead/`, three `ConLecheStatement` modules, `Doppio/Bytes/Decode.lean`, `Sha256.lean` and `Sha256Fast.lean`, `tools/asmread/allowed-instructions.tsv`, at their paths | Apache 2.0, `LICENSES/Doppio-LICENSE` |
| DeepMind code-verification, github.com/google-deepmind/code-verification | `af5086ea` (2026-12-19, engine v0.90.4) | from `arm64-semantics/`: `AsmCore/`, `Arm64/Trusted/` and their roots, three instruction test modules and their harness, `ProofLib/BV/KernelSat.lean`, at their paths | Apache 2.0, `LICENSES/DeepMind-code-verification-LICENSE` |

Kraken f354d1e3 is the commit Doppio builds X86WP against. Kraken's later
commits move its memory model to bytes (`Mem.loadBytes`, `BitVec.ofBytes`),
which X86WP's `Operand.lean` does not build with; Graken starts from
f354d1e3.

Every Lean module keeps its name (`Kraken.*`, `X86WP.*`, `AsmRead.*`,
`ConLecheStatement.*`, `Doppio.Bytes.*`, `AsmCore.*`, `Arm64.*`,
`ProofLib.BV.KernelSat`), so a project that used Kraken and a copy of X86WP
moves to Graken without changing an import. The first commit is Kraken's
tree as it was at f354d1e3, the second adds Doppio's files byte for byte,
7a2f378 adds DeepMind's the same way, and NOTICE lists the files changed
since.

## What's in it

| Library | What |
|---|---|
| `Kraken` (`Kraken.*`) | x86-64 and AArch64: syntax, semantics, parsers and printers, separation logic, tactics, and Kraken's own tests and examples |
| `KrakenAArch64` | the root module of the AArch64 part |
| `X86WP` (`X86WP.*`) | the program logic over Kraken's x86-64 semantics: rules for instructions, calls and loops, contracts, the `xstep` tactic; Graken's rules for the vector and bit-manipulation instructions (`X86WP/Rules/Vec.lean`, `X86WP/Rules/Bmi.lean`) |
| `AsmRead` (`AsmRead.*`) | `asm_text`: reads the assembly files that a MANIFEST pins by SHA-256 through Kraken's parser, refuses any instruction form not marked `allowed` in a list such as `tools/asmread/allowed-instructions.tsv`, and declares their program |
| `ConLecheStatement` | `Heap`, `KrakenWP.Host` and `KrakenWP.Infix`, the statement modules X86WP imports |
| `Graken` (`Graken.*`) | Graken's own: `Graken.Nasm`, the NASM code reader, and `asm_text_nasm` (`Graken.Nasm.AsmText`), AsmRead's command for NASM files; `Graken.ByteCheck`, the byte check of linked files (A5); see below |
| `AsmCore`, `Arm64` (`AsmCore.*`, `Arm64`, `Arm64.Trusted.*`) | DeepMind's AArch64 model, the base its proofs trust: decoder, machine state, evaluation and step relation, Linux layers; see below |
| `Arm64Testing` | DeepMind's instruction tests (`Arm64.Testing.Conformance.*`, `Arm64.Testing.SystemISATest`) and the harness they use |
| `KernelSat` (`ProofLib.BV.KernelSat`) | DeepMind's `bv_kernel` tactic; see below |
| `Doppio` (`Doppio.Bytes.*`) | `Decode`: `decode` reads one x86-64 instruction from bytes into Kraken's syntax, with its length (trusted: written from the Intel and AMD manuals; Graken's rows read the mandatory prefixes, the maps `0F 38` and `0F 3A` and VEX, the whole shift and rotate group, `movsx`, and every other integer form of the allowed list, which two disassemblers check as well). `Sha256`: SHA-256 as a function Lean's kernel computes, with its test vectors. `Sha256Fast`: a check the kernel runs on a 3 MB file in about a second, proved to agree with `Sha256` |

Kraken's executables: `krakenrunner_x64` and `krakenrunner_aarch64` run a
program in Kraken's semantics and drive its fuzzers, and `att2intel` prints
AT&T assembly as Intel syntax. Graken's: `byte_check`, the byte check (below).

## Building

```bash
lake build              # every library and executable but dm_silicon_eval (below)
```

The toolchain is `leanprover/lean4:v4.37.1` (`lean-toolchain`); with elan
installed, Lake fetches it on first use. Graken needs nothing besides Lean.
From another Lake project:

```toml
[[require]]
name = "graken"
git = "https://github.com/SorinS/goose-graken"
rev = "<commit>"
```

## Tests

`lake build` runs Kraken's Lean tests: the `*Tests` modules under `Kraken/`
(semantics, tactics, parsers, and printers, which must round-trip every
program of the hardware corpus), `Kraken/BugRepros/` and the examples;
DeepMind's instruction tests (`Arm64Testing`, below); and Graken's own,
`GrakenTests` (the NASM code reader's, below).
Kraken's differential tests check its semantics against a processor, Intel
SDE and QEMU. They need Linux, and the x86-64 ones an x86-64 machine; see
`Kraken/X64/Test/README.md` and `Kraken/AArch64/Test/README.md`:

```bash
python3 Kraken/X64/Test/asm_tests.py Kraken/X64/Test/asm          # binutils, bash tool/get-sde.sh
python3 Kraken/X64/Test/fuzz_x64.py --batches 10 --batch-size 100 --seed 1
python3 Kraken/AArch64/Test/asm_tests.py Kraken/AArch64/Test/asm  # an AArch64 cross toolchain, qemu-aarch64
python3 Kraken/AArch64/Test/fuzz_aarch64.py --batches 10 --batch-size 100 --seed 1
```

CI (`.github/workflows/ci.yml`) runs `lake build` and all four on
ubuntu-latest, and builds `dm_silicon_eval`. The processors of its runners
differ: natively, `fuzz_x64.py` leaves out the instructions of the ISA
extensions the processor lacks, and says which, and its run under Intel SDE
(Granite Rapids, `--avx512 --sde`) covers them, but for GFNI's three legacy SSE
forms, which SDE gets wrong (`Kraken/X64/Test/README.md`).

## NASM

goose-goose's output, goose-asm's input and the files the proofs read are to
be NASM text end to end. `Graken.Nasm` reads NASM-syntax x86-64 assembly into
exactly the values Kraken's AT&T parser gives for the same program written in
AT&T syntax (`Instr`, `Directive`, `Program`), and `asm_text_nasm` reads
pinned NASM files as `asm_text` reads AT&T ones, but for where it puts the
tables of a set's files (below): a proof does not depend on which syntax its
file is in. Kraken's AT&T parser and AsmRead are unchanged.

### The reader

`Graken.Nasm.parseProgram : String → Except String Program` reads a text;
`readText` gives each line's items with its line number, `readLine` one line
in a state (`default rel`/`abs`, the label that owns local labels). It is a
function over strings, run at elaboration time by `asm_text_nasm`.

| NASM | Kraken |
|---|---|
| destination first, `mov rax, rdx`; mnemonics and registers in any case | Kraken's constructors take the destination first |
| the operation width from the registers, else from `byte`/`word`/`dword`/`qword` (`oword`/`yword`/`zword` for vectors) on a memory operand | `Instr.regular aw w op`, `Instr.avx aw w op` |
| `[base + index*scale + disp]`: the first unscaled register is the base, a scaled one (even `*1`) the index; `nosplit`; 32-bit registers | `AddrExpr` with address width 32 for 32-bit registers |
| `[rel L]`, or `[L]` under `default rel` | `L(%rip)`: base `rip`, displacement `L - after_current_instruction` |
| `[abs L]`, or `[L]` under `default abs` | the bare `L` |
| numbers in nasm's spellings (`0x1f`, `1fh`, `0b101`, `17q`, `1_000`; `010` is ten), character constants, `+ - * / // << >> & \| ^ ~` in 64 bits | `ConstExpr.int64` |
| with labels: `L`, `L + 8`, `L - 8`, `b - a`, as written | `.label`, `.add`, `.sub` |
| `jmp L`, `call L`, `jcc L` (with `short`/`near`), `loop L` (`, ecx` or `a32`), `jrcxz`/`jecxz` | `.rel (L - after_current_instruction)` for `jmp`/`call`, the label for the others |
| `rep` and `a32` before `movs*`/`stos*` (`movsd` is the dword move) | `.movs rep`, `.stos rep`, address width 32 |
| `name:`, and a local label `.x`, which is `f.x` after `f:` as in nasm's symbol table | `Directive.label` |
| `db`/`dw`/`dd`/`dq`, one directive per value; `align n` and `align n, db b` | `Directive.word 1/2/4/8`; `Directive.align n (some 0x90)`, `(some b)` |
| `section`, `global`, `extern`, `static`, `bits 64`, `default rel`/`abs` | no directive (AsmRead's conventions use them) |
| `%line N[+M] [file]`, nasm's source-line directive | nothing: an empty line (below) |

goose-goose is to write `%line N+0 file.goose` before the instructions of
Goose line `N`, so that the debug information nasm and goose-asm's `-g`
write points at the Goose source: `%line N+M` makes its own line line `N` of the
file, and each line after it `M` further on (nasm 3.02's DWARF line table
puts the instructions at line `N`). nasm takes the directive before anything
else on its line and writes nothing for it, and the reader takes it as an
empty line: no item, no directive, and no instruction's term changes
(`Graken.Nasm.Lex`). It reads nasm's syntax: blanks, `%line` in any case, a
blank, `N` in decimal digits, optionally `+M` right after it (`M` in decimal
digits), and optionally blanks and a file name, quoted with `'` or `"`, or
unquoted, the rest of the line (its words joined by one blank, as nasm joins
them). The line numbers the reader gives, in `readText`, in its errors and in
`asm_text_nasm`'s errors and `NAME.lines`, stay the file's own lines: `%line`
changes only the lines nasm and goose-asm write in their messages, listings
and debug information.

Every `Operation` and `AvxOperation` of Kraken's syntax is read, with nasm's
aliases (`jz`, `cmovnae`, `setpe`, `sal`, `loopz`, `movsxd`, `vmovdqu64`, ...).
Beside nasm's own errors the reader refuses, with a message saying why, what
nasm 3.02 assembles but whose meaning would be a guess:

- a memory operand whose size nothing fixes (`inc [rax]`: nasm 3.02 takes the
  first form of its table, here `byte`, with no warning);
- an immediate that does not fit its field (nasm warns and truncates:
  `add rax, 0x80000000`), and `-129` for a byte;
- `rel` on a number or beside a register, and `[x]` with neither `rel`, `abs`
  nor a `default` (nasm warns and makes them absolute);
- `rsp` as an index and the scales 3, 5 and 9 (nasm rewrites them);
- `movzx r64, r/m32` and `bswap r16`, which nasm writes as other
  instructions under `-Ox` and refuses under `-O0`; `setcc` of 16 to 64
  bits and `inc rax, rbx` (APX forms); `ret n`, `lock`, `repe`, `syscall`,
  SSE4.2's string instructions and other instructions Kraken does not have;
- the vector registers 16 to 31 in an instruction that Graken reads only in
  its VEX encoding;
- the names of registers Kraken does not have (`ds`, `cr0`, `st0`, `k1`,
  APX's `r16`) and nasm's keywords (`far`, `wrt`), which would otherwise be
  read as labels;
- `$`, `$$`, products and shifts of labels, `times`, `equ`, macros, segment
  overrides;
- a line that nasm does not read as one line: one ending in `\`, which nasm
  joins to the next line before it removes comments (so a comment's `\`
  takes the next line into the comment), and one with a carriage return, a
  NUL or a ^Z, at each of which nasm ends a line; the reader's lines are the
  text between line feeds;
- a `%line` that nasm refuses, and one it takes whose meaning would be a
  guess: `N` or `M` in another spelling than decimal digits (`0x10`, `10h`,
  `1_000`) or not below 2^31 (nasm keeps them in a 32-bit `int`), `N-M` (a
  negative increment), an empty or unclosed quoted file name or anything
  after one (nasm ignores it, as it ignores gcc's flags there), an unquoted
  name that begins with `+` or `-` (nasm takes `%line 5 +1` as the file `+1`)
  or holds a quote, a backquote or `%` (where nasm reads a string or the
  preprocessor), anything but printable ASCII, and cpp's `# N "file"`.

Where nasm writes another instruction than the text says, the reader gives
what the text says, as Kraken's parser does for AT&T text. The effect is the
same, but the bytes decode to another value of Kraken's syntax, which the byte
check (A5, below) refuses as any other difference: a proved file must not use
these forms (goose-goose's emitter avoids them):

| text | nasm writes |
|---|---|
| `[rbx*2]`, `[rbx*1]`, `[rbx*2+8]` | `[rbx+rbx]`, `[rbx]`, `[rbx+rbx+8]`, unless `nosplit` |
| `test rax, [rdi]` | `test [rdi], rax`: one encoding for both orders |
| `xchg rbx, rcx`, `xchg bl, al` | `xchg rcx, rbx`, `xchg al, bl`: the first register in ModRM.reg (`87`, `86`) |
| `xchg eax, ebx`, `xchg rax, r15` | `xchg ebx, eax`, `xchg r15, rax`: `93`, `49 97`, the register in the opcode first |
| `xchg rax, rax` | `48 90`, which is `nop`; `xchg ax, ax` is `66 90`, which the decoder does not read (llvm-mc reads `nop`, GNU objdump `xchg %ax,%ax`) |
| `imul rax, 3` | `imul rax, rax, 3` |
| `mov rax, 1`, `mov r9, 7` (0 ≤ n < 2^32) | under `-Ox` (nasm's and goose-asm's default) `mov eax, 1`, `mov r9d, 7`; `strict qword`/`strict dword` keep 64 bits |
| `movsx ax, al`, `movsx eax, ax`, `movsxd rax, eax` | under `-Ox` `cbw`, `cwde`, `cdqe` (Kraken's `movsx` all the same) |

What Kraken's syntax has and NASM cannot write: a numeric RIP-relative
displacement (`8(%rip)`: nasm has no `rip` register, and `[rel 8]` is
absolute), 16-bit addresses (`jcxz`, `loopw`, `addr16`), GNU's `.nop`,
`.nops` and `.align n` without a fill, a high-byte register beside a REX
register (`movb %ah, %sil`), 8-bit `bt*`, and an immediate wider than its
field (`addb $65280, %al`).

### `asm_text_nasm`

```lean
import Graken.Nasm.AsmText

asm_text_nasm text from "../text/nasm/MANIFEST" sha256 "<MANIFEST's sha256>" allowed "../text/allowed-instructions.tsv"
```

declares what `asm_text` declares (`text.fn.<stem>`, `text.code`,
`text.rodata`, `text.labels`, `text.fns`, `text.lines`, ...), and each file's
table part, `text.rodata.<stem>`, for files `<stem>.asm` that the MANIFEST
pins; `asm_text_nasm_open ... outside [...]` is `asm_text_open`'s twin. Each
instruction's AT&T spelling in AsmRead's conventions
(`Graken.Nasm.ATT.attLine`: `leaq`, `cmovel`, `retq`, `callq`, `movabsq`, ...)
goes through Kraken's parser, whose term must be the reader's value and is the
one declared, and AsmRead's own `lexInstr`, `checkInstr` and allowed list
judge it: an instruction is allowed or refused whatever the syntax it is
written in. A file follows AsmRead's conventions in NASM's spelling: `bits 64`
and `default rel` may come first, then `section .text`, `global f` (or
`global f:function`), labels alone on their line, instructions, and optionally
`section .rodata` with labels, `align n, db 0` and `db`/`dw`/`dd`/`dq` of one
number each; a table is `<function>__<name>` or declared by `static T:data`.
Inside a function a NASM local label `.x` (`f.x`) may stand where AsmRead's
AT&T takes `f__x`. `%line` lines are empty lines, anywhere in a file, and the
positions (`text.lines`, `text.rodataLines`) and the lines errors name are the
file's own lines. `asm_file` blocks are not supported.

**Each file's tables are a fragment of their own.** A file's table part is
laid out as nasm lays out the `.rodata` of the file's object: from its own
origin, each `align n, db 0` padding with zeros to a multiple of `n` from
there. The linker places each object's section on its own, at a multiple of
the section's alignment (nasm's is the file's largest `align`, and at least
4), and wherever it likes among the other objects' sections. So each part is
`text.rodata.<stem>` (`[]` for a file without one), which a proof that reads
a table places by its labels, as it places the file's code,
`text.fn.<stem>`. `text.rodata` joins the parts in the MANIFEST's order with
nothing between them, as `text.code` joins the files' code, and
`text.rodataLabels` and `text.rodataLines` index it; it is not one placement.
Where each part lies, and that it begins at a multiple of its alignment, only
the linked file says: the byte check (A5, below) finds each part there by its
labels, and requires its alignments to hold and its bytes to be the part's.
`asm_text` lays out the tables of a set with one offset across its files, as
if they were one object, so the two commands give the same tables when at
most one file of the set has a table part.

### How it is tested

`lake build` runs these (`GrakenTests`):

| Test | What |
|---|---|
| `Equiv` | Kraken's AT&T reading, printed by Kraken's Intel printer, written in NASM syntax (`QWORD PTR [x]` is `qword [x]`, `OFFSET L` is `L`, `[rip+L]` is `[rel L]`, ...) and read back by the reader, is the same program: all 1,525 forms of the allowed list in the states `allowed` and `meaning-not-stepped`, 290 of the 306 programs of Kraken's printer corpus and 188 of the 191 of its hardware corpus (the others are those NASM cannot write, above, and `test_vpmovx_zmm.S`, whose zmm forms the reader refuses); and 98 NASM spellings Kraken's printer does not write |
| `Verdicts` | for the 1,578 rows of the allowed list (every state) whose AT&T line Kraken reads, AsmRead's verdict on the AT&T line and `asm_text_nasm`'s on the NASM one are the same (1,350 allowed, 228 refused) |
| `AsmText` | AT&T and NASM twins of goose-lean's `add3.s` and `qr_step.s` and of a file with a loop, a call and a table give the same terms under `asm_text` and `asm_text_nasm`, and a file calling outside the set under `asm_text_open` and `asm_text_nasm_open`; a local label; refusals that match the AT&T twins'; the NASM twins with `%line` lines among their lines (`tests/nasm/asmtext/line`) give the same terms, with the files' own lines in `lines` and in two refusals |
| `Tables` | two files that each have a table part (`tests/nasm/asmtext/tables`: `lo.asm`, and `hi.asm`, whose part opens with `align 8` and holds an `align 16`, so that one offset across the two would move it): the reader's view of each part, its bytes and its labels' offsets from its origin; in GNU ld's executable, lld's position-independent executable and lld's shared object of the two files' objects, every label of each part at the part's origin and the reader's offset, the origin a multiple of the part's alignment, the part's bytes there, and the byte check passing; in GNU ld's executable of the two files as one object, whose `.rodata` nasm lays out with one offset across both, hi.asm's part not where its labels put it, and the byte check failing at its lines |
| `Bytes` | the bytes `nasm -f bin` wrote for each line of `tests/nasm/bytes`, decoded by Doppio's decoder, are the reader's instruction (labels at their addresses, immediates modulo their width): 1,510 forms of the allowed list, 153 lines of hand-written programs with their data words, 179 lines of the shift and rotate group (`shifts.asm`), 297 lines of the other integer rows Graken added (`integer.asm`), and the 638 distinct lines goose-goose emits for its tests (`goose-goose.asm`, at nasm's default `-Ox`), none of them outside the decoder's table; 14 lines of the forms, EVEX, are outside it (under Plans); the lines marked `divergent:` differ as the table above says |
| `Reject` | the reader refuses the 39 lines of `tests/nasm/reject/nasm-refuses.asm` that nasm refuses, the 44 of `reader-refuses.asm` that nasm assembles, and the 35 `%line` lines of `line.asm`, 15 of which nasm refuses and 20 it takes, each message beside nasm's |
| `Line` | the reader refuses the lines nasm does not read as one: a line ending in `\`, even in a comment, and a carriage return, NUL or ^Z, each beside the bytes nasm writes for it; it reads the line number, increment and file name of nine forms of `%line` as nasm 3.02's DWARF line table has them, each an empty line, and refuses the preprocessor's other directives as before; its line numbers and errors after `%line` lines are the text's own lines; and the files of `tests/nasm/line` (two functions as goose-goose writes them, with 14 `%line` lines among them; every form above) and of `tests/nasm/asmtext/line`, read with and without their `%line` lines, give the same items, the same program and the same AT&T lines, which Kraken's parser reads as that program (but bytes, which it has no directive for) |

CI has no nasm, so its results are checked in: `tools/nasm/fixtures.py` (with
`NASM=path` for another nasm) regenerates `tests/nasm/bytes/forms.asm` (by
`tools/nasm/Forms.lean`), the bytes of every line of `tests/nasm/bytes` from
nasm's listing, and nasm's verdict on every line of `tests/nasm/reject`. The
files here come from nasm 3.02 (`tests/nasm/NASM-VERSION`).
`tools/nasm/goose_goose.py GOOSE_GOOSE LABEL` writes `goose-goose.asm` from a
goose-goose tree in which `make` has built stage 1: it runs stage 1 over the
programs of goose-goose's `tests/b1` and `tests/bench` and keeps each distinct
instruction line of the NASM files it writes, now those of `parity` 3a33676
(18 programs, 878 functions, 3,227 lines, 638 distinct); `fixtures.py` then
writes their bytes. At `-O0` nasm writes 44 of them with longer immediates,
which the decoder reads as well.

`tools/nasm/line_check.py` (with `NASM=path` and `GOOSE_ASM=path`; CI has
neither) checks the assemblers' side of `%line`. Each file of
`tests/nasm/line` and `tests/nasm/asmtext/line`, without its `%line` lines
and under the same name, must assemble to the same bytes in each of
`-f bin`, `-f elf64` and `-f win64` that the assembler takes it in. And with
`-g -F dwarf`, nasm's two objects must have the same `.text` and `.rodata`,
while only the one with `%line` lines names the files they give. With nasm
3.02 and goose-asm 0.3.1, all 25 assemblies are the same; 5 more are refused
both ways (nasm's `-f bin` takes no `global f:function`, its `-f win64` no
`static t:data`). nasm's debug information names the Goose files, so a check
of a binary's bytes against the proved program is unaffected by `%line`.

The decoder is trusted, and nasm's bytes show only the encodings nasm picks, so
the rows Graken adds among Doppio's (the shift and rotate group, `movsx` and
the other integer rows), `lea`'s and Doppio's `87` and `FF` are checked against
two disassemblers as well: `tools/decoder/crosscheck.py` writes each row's
opcode at every ModRM byte under 15 prefix sets (none, `66`, eight REX bytes,
`66` with REX.B or REX.W, `F2`, `F3`, `67`), with SIB bytes, displacements and
immediates where they go, and each row without ModRM (`90+r`, `B0+r`, `68`,
`E3`, `FC`, `FD` and the string moves and stores) after these and every REX
byte, its immediate at the edges of its field and `jrcxz` at all 256
distances, the string moves and stores also with `rep` before REX and `66`.
llvm-mc and GNU objdump disassemble each instruction, and
`tools/decoder/CrossCheck.lean` requires the decoder's instruction to be what
Kraken's AT&T parser reads in both disassemblers' text, and as long: an `xchg`
of two registers in either order (the disassemblers print opposite orders, and
it is one instruction), `jrcxz` by its distance, and a text the parser cannot
read listed apart, to be checked by hand. With llvm-mc 23.1 and GNU objdump
2.47, of the 148,941 instructions of these 36 rows, 91,340 are read alike by
all three and none otherwise; 14 are apart, `call` and `jmp` through memory at
an absolute address, which Kraken's parser cannot write and both disassemblers
read at the decoder's address and length. The decoder refuses the other
57,587: 13,146 that both disassemblers refuse too (`lea` of a register, the
blank members of the groups of `FE`, `FF`, `0F BA` and `8F`), and the forms it
leaves out, which the disassemblers read: `F2`, `F3` or `67` before the opcode
(but `F3` as the `rep` of a string move or store, and tzcnt's); `66` with
REX.W or before an operation on bytes, `cld` or `std`, where the processor
ignores it, and before `push`, `pop` (16 bits), `call`, `jmp` and `jrcxz` (a
16-bit target to AMD, ignored by Intel); `66 0F BF`, a word to a word, in
neither manual's table; `/6` of the shift group and `/1` of group 3, blank in
Intel's map (GNU objdump reads AMD's second `shl` and `test` there, llvm-mc
refuses them); far `call` and `jmp` (`FF /3`, `/5`); `66 90` (llvm-mc reads
`nop`, GNU objdump `xchg %ax,%ax`) and `F3 90`, `pause`; a REX before another
prefix, which the processor ignores. It needs both disassemblers, so CI does
not run it.

## Vector and crypto instructions

S1 adds to Kraken's x86-64 model the integer vector and the crypto instructions
that crypto code uses, in their legacy SSE and their VEX forms, each in every
layer: its syntax and its semantics in Kraken (from the SDM's pseudocode),
Kraken's AT&T parser, the NASM code reader, both printers, a step rule in X86WP, the
rows of the allowed list (`allowed`, with the rule), the rows of the decoder,
and tests.

| Family | Instructions |
|---|---|
| crypto | AES-NI (`aesenc`, `aesenclast`, `aesdec`, `aesdeclast`, `aesimc`, `aeskeygenassist`), PCLMULQDQ, SHA-1 (`sha1rnds4`, `sha1nexte`, `sha1msg1`, `sha1msg2`; Kraken has SHA-256's), GFNI (`gf2p8mulb`, `gf2p8affineqb`, `gf2p8affineinvqb`) |
| bits | CRC32, POPCNT, LZCNT, TZCNT, ADX (`adcx`, `adox`), BMI1 (`andn`, `bextr`, `blsi`, `blsmsk`, `blsr`), BMI2 (`bzhi`, `mulx`, `pdep`, `pext`, `rorx`, `sarx`, `shlx`, `shrx`) |
| SSE2 to SSE4.1 | `padd` and `psub` of every width, `pmuludq`, `pmulld`, `pmullw`, `pmulhw`, `pcmpeq`, `pcmpgt`, `pmin`, `pmax`, `pack`, `punpck`, `psll`, `psrl`, `psra`, `pslldq`, `psrldq`, `pextr`, `pinsr`, `pmovzx`, `pmovsx`, `ptest`, `pblendvb`, `pblendw`, `palignr`, `pshufb`, `pshufd`, `pshufhw`, `pshuflw`, `pand`, `pandn`, `por`, `pxor`, `movd`, `movq`, the 128-bit moves |
| VEX | the VEX forms of these on xmm and ymm, with VAES and VPCLMULQDQ on ymm; AVX2's `vpermd`, `vpermq`, `vperm2i128`, `vpbroadcast`, `vinserti128`, `vextracti128`, `vpblendd`, `vpsllv`, `vpsrlv`, `vpsrav`; `vzeroupper` |

The semantics are in `Kraken/X64/Aes.lean` (FIPS 197's S-boxes, rounds and key
assist), `Sha1.lean` (FIPS 180-4), `Gfni.lean` (the inverse and the affine
transformation in GF(2^8)), `Bits.lean` (`pdep`, `pext`, CRC-32C) and lane
helpers in `SIMD.lean`. A legacy SSE form keeps the bits of its register above
128 and checks the alignment of a 16-byte memory source; a VEX form clears the
bits of its destination register above its width and checks no alignment.

`lake build` runs the semantics against published values
(`Kraken/X64/CryptoTests.lean`: FIPS 197's key expansion, cipher and inverse
cipher through the instructions and its rounds on ymm, the S-box as GFNI's
affine inverse, FIPS 180-4's "abc" through the SHA-1 instructions, the
products of Intel's carry-less multiplication white paper, CRC-32C's check
value) and the SDM's examples (`Kraken/X64/SimdTests.lean`), and the parser,
printer and NASM tests over the new forms. On hardware, 40 programs in
`Kraken/X64/Test/asm` cover them (`asm_tests.py`), and every new mnemonic is in
the fuzzer's pool (`fuzz_x64.py`); a program whose `# Requires:` line names a
CPU flag the host lacks (`sha_ni`, `gfni`, `vaes`, ...) is not run natively, nor
are the fuzzer's instructions of an extension the host lacks.

`GrakenTests/Demo/Clmul.lean` proves a NASM routine with these instructions:
`tests/simd/clmul/clmul64.asm` returns in `rdx:rax` the carry-less product of
`rdi` and `rsi` (`movq`, `pclmulqdq`, `movq`, `pextrq`). `asm_text_nasm` reads it
pinned by its SHA-256, X86WP's rules step through it, and
`clmul64_meets_code` says that `rdx:rax` is `BitVec.clmul a b` under the System V
contract, with the standard axioms only. `GrakenTests/Demo/VexSteps.lean` checks
that `xrun` steps by itself through a routine of 21 VEX instructions on ymm
(`tests/simd/vex/vexmix.asm`: broadcasts, lane arithmetic, permutes, shifts,
blends, VPCLMULQDQ, VAES, `vptest`, `vzeroupper`, ...).

Not in S1: SSE4.2's string instructions, floating point, FMA, F16C, AVX-512 (the
EVEX encodings; the VEX forms take the registers 0 to 15), AMX and the gathers.
The immediate shifts of a memory operand (`vpsrld $n, m, %xmm`) exist only in
EVEX and stay `meaning-not-stepped`. Kraken's parser reads some EVEX forms of
S1's instructions all the same (on zmm, or on the registers 16 to 31), which
the fuzzer runs under SDE with `--avx512`: so it found that `vpmovzxdq m256,
%zmm` and the five other extensions into zmm from lanes of half its width read
16 bytes in Kraken where the processor reads 32; they read 32 now. The allowed
list has none of them, and AsmRead reads no zmm register.

## The byte check (A5)

A proof is about the program Graken's reader reads from a pinned file; what
runs is the bytes an assembler wrote and a linker placed. `byte_check` checks
the one against the other in the linked x86-64 ELF file, so that neither the
assembler nor the linker has to be trusted:

```bash
lake build byte_check
.lake/build/bin/byte_check [-v] EXECUTABLE ([--prefix P] [--sha256 H] MANIFEST)...
```

EXECUTABLE is an executable, a position-independent executable or a shared
object. Each MANIFEST is one that an `asm_text_nasm` line reads; `--sha256`
pins it as that line does, and `--prefix` gives the prefix the assembler put
before its files' global and extern names (nasm's and goose-asm's `--prefix`).
For every file the MANIFEST pins (each checked against its SHA-256):

| | |
|---|---|
| its symbol | the file's code begins with a global label, and exactly one symbol of the executable has that name (prefixed), in `.text` |
| its instructions | from that address, each instruction line's bytes, decoded by Doppio's decoder, are the instruction Graken's reader gives for the line, in order (`Graken.ByteCheck.same`: the labels at their addresses, the immediates of narrow operations modulo their width, which is all Kraken reads of them, and nothing else normalized); each label is where the decoding reaches it; a global label is at its symbol, and a local symbol with a label's name inside the file's code is at the label |
| its calls out | each name the file declares `extern` is the one symbol of that name (prefixed), and every call, jump or RIP-relative operand that names it reaches exactly that address: the relocations the linker applied, checked rather than trusted |
| its tables | the file's `.rodata`, laid out as nasm lays out the file's object's (words of one number, `align n, db 0`, from the file's own origin), which is how `asm_text_nasm` lays out the file's table part, is at the address its first use reaches; every `align` holds there, every use reaches its label, and the executable holds the table byte for byte |

It prints a line for each file (with `-v` every instruction, its address and
bytes), and for each failure `FAIL`, the file's line and why; it exits with 1
if there is one. What it would have to guess about is a failure, never a skip:
a file whose code does not begin with a global label, a name with no symbol or
two, an instruction its decoder has no row for, a table no instruction uses.

**It reads the file as the loader does.** `Graken.ByteCheck.Elf` reads the
header, the section headers, `.symtab` and the program headers, and nothing
else. The bytes at an address are those of the one `PT_LOAD` segment that maps
them from the file, which must be readable and not writable, and executable
for code; the section holding them (`.text`, `.rodata`) must put the same
bytes of the file there. A file whose dynamic section has `DT_TEXTREL` or
`DF_TEXTREL` is refused: without it the dynamic linker writes nothing into a
segment that is not writable, so the bytes checked are the bytes that run. The
symbol table, which the loader does not read, only says where to look. A
table's address is read off the printing of its first use (`[rip+d]`), which
need not be trusted: every use is then compared with the reader's
instruction, the table at that address.

**What it shows, and what it trusts.** A theorem of goose-lean's `asm/` holds
for any placement of its code, `XInfixAt code k`: the code an infix of the
host program, under any layout of instruction sizes, the labels where the
layout puts them. The check exhibits that placement in the linked file: the
decoded lengths are a layout under which the bytes at the symbol are `code`,
and each name the code reaches outside it (`label! "gg_asm_division_by_zero"`
in an `ends`) is its symbol's address. It trusts the decoder (written from the
Intel and AMD manuals, Graken's rows cross-checked against llvm-mc and GNU
objdump), itself (`Graken/ByteCheck/`, under 700 lines of Lean with their
comments, compiled: a checker, not a theorem), Graken's NASM code reader and
AsmRead's SHA-256, the system's loader, and the prefix it is given (a wrong
one makes it fail, not pass on other bytes). Kraken's semantics stands for
the processor, as in every proof.

**How it is tested.** `tools/bytecheck/fixtures.sh` (with `NASM=`, `GNU_LD=`,
`LLD=`; CI has none of them, so the files are checked in, their versions in
`tests/bytecheck/VERSIONS`) links six sets of NASM files: `tests/nasm/asmtext`'s
`twins` (a table with its alignments, a loop, a call inside the set), `line`
(the same with `%line` lines, prefixed `line_`), `local` and `open` (a call
and a tail call outside the file), and goose-goose's `grid_cell` pair and
`hash_rounds` loop from goose-lean, prefixed as goose-lean links them, with
an entry that is not checked (`tests/bytecheck/start.asm`). GNU ld writes an
executable whose one segment holds `.text` and `.rodata`, lld a
position-independent executable and a shared object (`-Bsymbolic`, as goose
run's JIT library is linked). `GrakenTests/ByteCheck.lean`, which `lake
build` runs, requires every file of the six sets to pass in all three; the
stripped executable and one with `DT_TEXTREL` to be refused; and each of these
corruptions of the GNU executable, made in memory, to fail at its line: a byte
of an instruction (`shl eax, 17` for `shl eax, 16`), a call pointed at another
function, a jump one byte short, a byte of a table, the use that places a
table moved by 8 bytes, the code's segment made writable, a MANIFEST that is
not the one pinned. The script also links, apart, `tests/nasm/asmtext/tables`,
two files that each have a table part: each file as its own object
(`tables-gnu.elf`, `tables-lld-pie.elf`, `tables-lld-so.elf`), where the check
must pass and each part must be where `asm_text_nasm` puts it, and the two as
one object (`tables-one-object.elf`, from `tests/bytecheck/tables-one-object.asm`,
which includes both), whose `.rodata` nasm lays out with one offset across
both files, where the check must fail at the second file's table
(`GrakenTests/Tables.lean`). goose-lean's link test runs `byte_check`
on every program `goose build` links and every JIT library `goose run` loads,
with nasm and with goose-asm, and on corrupted copies of them.

The ELF reader is trusted, so two other readers check it:
`tools/bytecheck/crosscheck.py BYTE_CHECK EXECUTABLE ARG...` (`READELF=`,
`OBJDUMP=`; not in CI, which has neither) runs `byte_check -v`, which prints
every instruction and every table line with its address and bytes, and
requires `readelf -s` to give each file's symbol the same address, `objdump -d`
to decode an instruction with the same bytes at each address, and
`objdump -s` to show each table line's bytes there. With GNU binutils 2.47
and with LLVM 23's tools, the three fixtures (11 symbols, 117 instructions,
16 table lines each), the three of the tables set (2 symbols, 9 instructions,
8 table lines each) and the eight programs of goose-lean's link test (8
symbols, 81 instructions each) are read alike.

## Plans

The NASM code reader (N1), the vector and crypto instructions (S1) and the byte
check (A5) are above. The decoder reads every line goose-goose emits for its
tests and every integer form of the allowed list. Of the allowed list's forms,
14 lines are outside its table, all EVEX: `vpermi2b`, `vpermi2w` and `vprorq`
of xmm and ymm, and `vpsrld` of memory by an immediate. Reading them needs the
EVEX prefix (its masks, zeroing, broadcast and the displacement scaled by the
operand's size), which no other form of the list uses; until then the byte
check refuses a file that uses them.

Kraken's README is kept as `docs/kraken/README.md`, and `GUIDELINES.md` is
its guide to the design of the semantics.

## DeepMind's AArch64 model

From DeepMind's [code-verification](https://github.com/google-deepmind/code-verification)
at `af5086ea` (2026-12-19, the repository's tag v0.5.0, its engine
`arm64-semantics` at v0.90.4): the AArch64 semantics that DeepMind's
machine-code proofs of libsignal stand on ("AlphaProof Code: Verifying
Signal's Security at the Machine-Code Level"), its instruction tests, and its
bit-vector tactic `bv_kernel`. It is here for when Goose has an AArch64
backend and proved NEON crypto kernels: nothing in Graken uses it yet, and a
project that requires graken builds it only if it imports it. The files are
DeepMind's, unchanged, under their own names; Lean 4.37.1 builds them as
they are (DeepMind's toolchain is v4.36.0).

| Module | What |
|---|---|
| `Arm64.Trusted.ISA.Syntax` | `Instr`, one constructor per instruction class (105, `sve` among them) |
| `Arm64.Trusted.ISA.Decode` | `decode : BitVec 32 → Option Instr`, written from Arm's A64 specification (XML and ASL) |
| `Arm64.Trusted.ISA.State` | `CpuState OsExt VmExt`: X0–X30, SP, PC, NZCV, V0–V31 (128 bits), FPSR, TPIDR_EL0, DIT, SVE state, byte memory with per-byte permissions; `CpuState Unit Unit` needs no OS |
| `Arm64.Trusted.ISA.Eval` | `execInstPure : Instr → CpuState → CpuState`: base A64, LSE atomics, CRC32, integer NEON (all lane widths, TBL/TBX, permutes, saturating forms that set FPSR.QC), scalar IEEE binary32/64 under FPCR = 0, AES, SHA-1, SHA-256, SHA-512, SHA-3 (EOR3, BCAX, RAX1, XAR), PMULL/PMULL2 (8H and 1Q); SVE/SVE2 in `SveEval*`. What it does not model fails closed (`.Exception`) |
| `Arm64.Trusted.ISA.Semantics` | `Step`, `Steps`, `StepReaches`: fetch 4 bytes at PC from executable memory, decode, execute; `SVC #0` through an OS-given relation, which by default traps |
| `Arm64.Trusted.SystemISA` | the privileged ISA (EL1, exceptions, interrupts) |
| `Arm64.Trusted.Linux`, `Syscalls`, `Process` | Linux user space: 32 syscalls, signals, the static ELF loader, and `ElfRunsTo`, a statement about every run of an ELF binary |
| `AsmCore.*` | what is not AArch64-specific: `Mem`, bit-vector, byte and SIMD lane helpers, Linux state and syscall handlers, the ELF64 loader |

The model reads bytes, not text: a proof about it is about the bytes an
assembler wrote, so no assembly reader is trusted. It is single-threaded:
barriers are no-ops and acquire and release are plain accesses. It is a
processor without pointer authentication, so arm64e code is out of reach and
plain arm64 is not. DeepMind's README (`docs/deepmind/README.md`),
`Arm64/README.md`, `Arm64/TESTING.md` and the READMEs under `Arm64/Trusted/`
come with it, unchanged; their links name files of DeepMind's repository that
Graken does not have.

DeepMind checked the model against Sail's Armv9.4-A model, Unicorn, LLVM and
qemu, and audited it against Arm's ASL, but not against a processor (Graken
checks it against an Apple M1 and Graviton4, below). `Arm64Testing` holds its
tests that need nothing but Lean, which `lake build` runs: `decide +kernel`
theorems that `decode`, the untrusted encoder
`Arm64.encode` (`Arm64/Testing/Harness/Encode.lean`) and `execInstPure`
agree with Arm's encodings and with known values (PMULL products, SHA and
AES forms, AdvSIMD shifts and immediates, SVE, the privileged ISA).

On an M1 (8 cores), the lift adds 232 jobs and 26 s to a clean `lake build`:
645 jobs in 120 s, against 413 in 94 s without it (CPU time 602 s against
457 s), with a peak of 2.7 GB. `IsaConformance` and `SystemISATest` take
about 50 s each and finish the build.

Left out, and why:

- `Specs/`: the specification languages of DeepMind's whole-binary proofs
  (Rust ABI, constant time, codecs). Nothing copied needs them.
- `ProofLib/` but `KernelSat`: DeepMind's program logic (about 790,000
  lines, on its own copy of iris-lean), whose use is a later choice. Its
  fast runner, `ProofLib.Arm64.FastExec`, is not self-contained: its `State`
  imports `HoareHookBridge`, which imports `ProofLib.Logic.Core`,
  `ProofLib.Logic.ABI`, `ProofLib.Process.FastElf` and
  `ProofLib.Arm64.V4.Arm64Abi`. The compiled runners the docs name
  (`elf_run`, `unit_tests`) are not in DeepMind's export.
- The rest of `Arm64/Testing/`: the differential harness and its test
  generators (they assemble text through DeepMind's Rust tools and compare
  with Sail and Unicorn), the Linux syscall and process regressions (not
  instruction tests), and the `include_bytes%` and `file_bytes%` tests,
  whose fixtures are a compiled Rust binary and a file the export lacks.
- `tools/`, `scripts/`, `VerifiedLibraries/`, `CaseStudies/`,
  `Equivalence/`, and everything outside `arm64-semantics/`: the libsignal
  proofs and `third_party/` (libsignal's AGPL code among it).

Two of the copied modules can act when elaborated, and only when used:
`file_bytes%` (`AsmCore/Surface/FileBytes.lean`) reads a file and runs
`sha256sum` on it, and `include_bytes%` (`AsmCore/Surface/IncludeBytes.lean`)
reads a file; nothing here uses either. `bv_kernel` writes a CNF file under
`.lake/bv_kernel_tmp/`, runs `cadical` on it and reads its proof.

### `bv_kernel`

`bv_kernel` (`ProofLib.BV.KernelSat`) proves a fixed-width bit-vector goal:
`bv_normalize`, then bit-blasting into an and-inverter graph with a proof for
each bit, a refutation by the `cadical` that ships beside `lean`, and the LRAT
proof trimmed and rebuilt as a term that Lean's kernel checks. Unlike
`bv_decide` it uses no `Lean.ofReduceBool`, so its theorems rest on the three
standard axioms only and the independent checkers accept them.
`GrakenTests/BvKernel.lean`, which `lake build` runs, proves with it 25 facts
that Kraken's x86-64 semantics and X86WP's rules leave to arithmetic, at 8,
16, 32 and 64 bits: `add` and `lea` (the carry-save identity, the carry and
the borrow that `cf` reads, a 32-bit result zero-extended into its 64-bit
register), `xor`, `rol` and `ror` (`BitVec.rotateLeft` as two shifts, and the
ChaCha20 quarter-round step goose-lean's `qr_step` proves), `shl`, `shr` and
`sar`, and `movzx`, `movsx` and `movsxd`. Each theorem's axioms are checked to
be `propext`, `Classical.choice` and `Quot.sound`, and a false rotation is
refused with cadical's counterexample.

On the M1, the 25 proofs take 2.8 s of tactic time and 0.55 s of kernel
checking in all; the largest, `add_xor_and_64`, 0.5 s and 0.17 s, with a
term of 121,421 nodes (672,428 unshared). Eight go through cadical, twelve
are refuted by the bit-blaster's constant folding, and five are closed by
`bv_normalize` alone. `tools/deepmind/recheck-bv.sh` re-checks them as
goose-lean's `asm/recheck.sh` does: the toolchain's lean4export writes the 25
theorems and what they use, 2,981 declarations (34 MB), and con-leche accepts
them in 0.9 s and con-ron in 2.4 s, both in their `--verified` mode.

### On processors: an Apple M1 and Graviton4

DeepMind's model has been checked against Sail, Unicorn and qemu but never
against a processor. `tools/deepmind/silicon/check.sh [CASES [SEED [LOG]]]`
checks it against the AArch64 processor it runs on, under macOS on Apple
silicon or Linux on arm64 (so not in CI): it has run on an Apple M1, and on
AWS Graviton4 (Neoverse V2, an Armv9.0 processor), whose SVE2 no Apple
processor has.

- `forms.h` lists 243 instructions, each a line of assembly with the feature
  it needs and operands among v0–v7 and x0–x7: AES (6: `AESE`, `AESD`,
  `AESMC`, `AESIMC`, two in place), SHA-1 (6), SHA-256 (4), SHA-512 (4),
  SHA-3 (7: `EOR3`, `BCAX`, `RAX1`, `XAR` with four rotations), PMULL and
  PMULL2 in both widths (4), CRC32 and CRC32C at every width (8), TBL and TBX
  with one to four tables (12), integer NEON (109: arithmetic, logic,
  compares, across-lane and widening forms, by-element `MUL`, `UMULL` and
  `SDOT`/`UDOT`, shifts with their immediates, narrowing,
  `REV16`/`REV32`/`REV64`, `EXT`, `ZIP`, `UZP`, `TRN`, `DUP`, `INS`, `UMOV`,
  `SMOV`, `MOVI`, `MVNI`, `ORR` immediate), saturating NEON that sets FPSR.QC
  (11), moves between the register files (6), base integer (31: flags,
  carries, `UMULH`, divides, bitfields, `CCMP`, ...) and scalar IEEE floating
  point (35, with FPSR's flags and `FCMP`'s NZCV).
- `sve.h` lists the SVE and SVE2 instructions, for a processor with SVE, at a
  vector length of 128 bits (z0–z7 are then v0–v7), with operands among
  z0–z7, p0–p7 and x0–x7. Its 462 `F` lines are the model's SVE instructions
  that need no memory: integer arithmetic and logic, predicated, unpredicated
  and immediate, with dot products, `INDEX` and `ADR` (91); shifts, with
  SVE2's rounding, saturating and accumulating ones (44); permutes (73:
  `TBL`/`TBX` with one and two tables, `ZIP`/`UZP`/`TRN`, `EXT`, `REV` and
  `REVB`/`REVH`/`REVW`, `DUP` and `CPY`, `SEL`, unpacking, `INSR`, `SPLICE`,
  `COMPACT`, `LASTA`/`LASTB`, `CLASTA`/`CLASTB`); predicates (86: `PTRUE(S)`
  with patterns, `WHILE*` with SVE2's, logic, `SEL`, `PTEST`,
  `PFIRST`/`PNEXT`, `BRK*`, permutes, `PUNPK`, `CNTP`, increments by predicate
  and by pattern with saturation, `RDVL`/`ADDVL`/`ADDPL`,
  `SETFFR`/`WRFFR`/`RDFFR(S)`, `CTERM`); compares into predicates (28);
  reductions (19); SVE2 integer (65: halving, saturating, multiplies by
  vector and by element, widening, narrowing); SVE2's `EOR3`, `BCAX`,
  `BSL`/`BSL1N`/`BSL2N`/`NBSL`, `XAR` and `EORBT`/`EORTB` (19); `PMUL` and
  `PMULLB`/`PMULLT` to 16 and 64 bits (6); and a sample of floating point
  (31). Its 34 `X` lines are instructions the model does not have, SVE2-AES,
  `PMULLB`/`PMULLT` to 128 bits, `RAX1`, `BDEP`/`BEXT`/`BGRP`, and I8MM and
  BF16 in SVE and in AdvSIMD: the processor runs them, and the check is that
  the model fails closed. Its 9 `sve2p2` lines are SVE2.2's zeroing forms of
  integer unary instructions, which the model decodes (below).
- `native.c` runs each one on the processor: the word the C compiler's
  assembler made of the line is patched into a stub, which loads random
  inputs into v0–v7, x0–x7, NZCV and FPSR, and for SVE forms p0–p7 and FFR,
  executes the word and stores them back. One harness serves both systems,
  with per-OS parts: on macOS a `MAP_JIT` page, `pthread_jit_write_protect_np`,
  `sys_icache_invalidate` and `sysctl hw.optional.*`; on Linux a page that is
  never writable and executable at once (`mmap`, `mprotect` to patch),
  `__builtin___clear_cache` and `getauxval(AT_HWCAP, AT_HWCAP2)`. A form runs
  only where the system says the processor has its feature, and a word the
  processor refuses (SIGILL) is reported, not fatal. SVE forms run at a
  vector length of 128 bits, which Linux is asked for when it is another. The
  inputs lean to the edges: special words, small bytes and lanes (table and
  `DUP` indices, shift amounts), predicates of every element size, their
  prefixes and random bits, and in floating-point lanes zeros, infinities,
  quiet and signalling NaNs, subnormals, ties, and the bounds of the integer
  conversions; FFR and p7 hold monotonic predicates only, since `WRFFR` of
  any other value is UNPREDICTABLE. It refuses to run unless FPCR is 0, the
  value the model pins, and checks first that each stub with a `NOP` gives
  back its inputs.
- `SiliconEval.lean` (`dm_silicon_eval`, built on demand, not by `lake build`)
  decodes the same word with DeepMind's `Arm64.decode`, runs
  `Arm64.execInstPure` on a `CpuState Unit Unit` holding the same inputs (its
  SVE state at the model's default vector length, 128 bits), and requires the
  model to run (status `.Running`, PC + 4) and to give the processor's v0–v7,
  x0–x7, NZCV, FPSR, p0–p7 and FFR; it prints every difference with its
  inputs, lists the forms the processor did not run and why, and says
  whether DeepMind's encoder gives the word back.

On an M1 (macOS 26.6.2, Apple clang 21), with seed 1 and 4,096 cases per
instruction, then seed 2 and 16,384: 4,976,640 cases, and the model and the
processor agree on every one; every word decodes, and the encoder gives
each back. The vector form of `UDOT` (`udot v0.4s, v1.16b, v2.16b`) does not
decode: the model has `SDOT` and `UDOT` by element only, as its README says,
so `forms.h` takes the by-element form. The shared harness gives the M1 the
same words and inputs as before (with seed 1 its records for `forms.h` are
the earlier harness's, byte for byte), and its run of seed 1 agrees on all
995,328 cases.

On Graviton4 (EC2 c8g.xlarge, Ubuntu 24.04.5, Linux 7.0), with clang 18 and
seed 1, then with GCC 14 and seed 2, 4,096 cases per form each (the two
assemblers make the same words): 5,775,360 cases, and the model and the
processor agree on every one.

| Family | Forms | Cases | Differ |
|---|---|---|---|
| `aes`, `sha1`, `sha256`, `sha512`, `sha3`, `pmull`, `crc32` | 39 | 319,488 | 0 |
| `tbl`, `neon`, `neonsat`, `fmov` | 138 | 1,130,496 | 0 |
| `base`, `fp` | 66 | 540,672 | 0 |
| `sve-int` | 70 | 573,440 | 0 |
| `sve-logic` | 21 | 172,032 | 0 |
| `sve-shift` | 44 | 360,448 | 0 |
| `sve-perm` | 73 | 598,016 | 0 |
| `sve-pred` | 86 | 704,512 | 0 |
| `sve-cmp` | 28 | 229,376 | 0 |
| `sve-reduce` | 19 | 155,648 | 0 |
| `sve2-int` | 65 | 532,480 | 0 |
| `sve2-bitwise` | 19 | 155,648 | 0 |
| `sve2-pmull` | 6 | 49,152 | 0 |
| `sve-fp` | 31 | 253,952 | 0 |

The 34 instructions outside the model ran on the processor, and the model
fails closed on each: 32 do not decode, and `BFCVT` (scalar) and `BFCVTN`
decode as classes of floating point and AdvSIMD whose evaluation refuses them
(`.Exception`). Every word the model decodes, SVE ones included, comes back
from DeepMind's encoder. The model decodes SVE2.2's zeroing (`Pg/Z`) forms of
`ABS`, `NEG`, `SXTB`, `NOT`, `CNT`, `REVB`, `RBIT`, `SQABS` and `SQNEG`,
encodings that were unallocated before SVE2.2 added them; its decoder means
to (it names only SVE2.2's zeroing floating point as left out), and it gates
no instruction on a feature. Graviton4, an Armv9.0 processor, raises SIGILL
on each. That is neither a fault of the model's semantics nor of the
harness, but a difference of features: the model describes a later processor
than Neoverse V2, so for code meant for Neoverse V2 an allowed-instruction
list, not the model, must keep these out. The check does not cover SVE's
memory instructions (contiguous, gather and scatter, first-fault and
non-fault loads, which the model has), `MOVPRFX` (on its own, constrained
unpredictable), half-precision floating point, or vector lengths other than
128 bits. A run of all 748 forms takes about two minutes on Graviton4.

### Syncing again

DeepMind's repository is an export of an internal one and moves fast (four
engine versions in six weeks). Graken takes a new export only on purpose:
`tools/deepmind/sync.sh [--apply] [--tree DIR]... [--map OLD=NEW]... COMMIT`
clones the repository into a temporary directory and compares COMMIT with
`tools/deepmind/MANIFEST`, which names each DeepMind file here, its path under
DeepMind's engine directory and its blob. It reports each file as unchanged,
changed (lines added and removed, imports gained and lost), moved (found by
its name, or as `--map` says) or gone, the Lean and Markdown files COMMIT adds
to the directories Graken takes whole (`AsmCore/`, `Arm64/Trusted/`, and each
`--tree`), and COMMIT's toolchain. Without `--apply` it changes nothing; with
it, it writes COMMIT's files and the MANIFEST and lists the imports no file
here provides. Then `tools/deepmind/review.sh`, the review these files had
before Graken first built them: Google's header on every Lean file, no other
notice, no mention of the AGPL, and every line that can act when Lean
elaborates the files (`initialize`, `IO`, processes, new syntax and
elaborators, `#eval`, `unsafe`, `native_decide`, ...) listed to be read; at
`af5086ea` those are the `ascii!` macros, `file_bytes%` and `include_bytes%`
(above), the test file's tactic macros, and `bv_kernel`'s two `initialize`s
and its run of cadical. Then `lake build`, the changes Lean 4.37.1 needs
(marked as NOTICE says), NOTICE, README, the lakefile's globs for moved
modules, and a commit.

DeepMind's open pull request #27 (head `ebc9f66a`, 2026-12-26, engine v0.96.3
on Lean 4.37.0), which this lift does not take, would bring
(`sync.sh refs/pull/27/head`, 2026-12-29):

- the engine directory renamed `asm-verify/`;
- 66 of the 121 files changed, among them `Eval.lean` (+321 −169), `Float.lean`
  (+70 −63), `State.lean` (+124), `Linux/Effects.lean` (+390 −131),
  `Harness/SyscallExec.lean` (+2,293 −23) and `IsaConformance.lean` (+149
  −13); 56 unchanged;
- 14 new files in `AsmCore/` and `Arm64/Trusted/`, all file-system and
  socket syscalls (`Fs/Namei`, `Readdir`, `Sync`, `Utimes`, `Path`,
  `Net/Socket`, `Linux/Fs`, `Linux/Socket`);
- `KernelSat.lean` moved to `ProofLib/Core/BV/` (the module
  `ProofLib.Core.BV.KernelSat`, +158 −54: a timeout and limits on conflicts
  and proof size, cadical found through Lean's own `bv_decide` settings), so
  the `KernelSat` library's glob and `GrakenTests/BvKernel.lean`'s import
  would follow, and `ProofLib/BV/README.md` moved to `ProofLib/Arm64/BV/`.

Applied in a scratch copy with those two lines changed, it builds with Lean
4.37.1 as it is (262 jobs, no warnings), `bv_kernel`'s tests pass, and its
model agrees with the M1 on all 995,328 cases of the silicon check's
`forms.h` (seed 1). Its experimental x86-64 model would come in with
`--tree X86/Trusted --tree X86/Trusted.lean --tree X86.lean`.

## License

Apache 2.0 (LICENSE). The files from Kraken also carry Kraken's MIT licence
(`LICENSES/Kraken-LICENSE`); those from Doppio come under Apache 2.0
(`LICENSES/Doppio-LICENSE`, with `LICENSES/Doppio-THIRD-PARTY-NOTICES.md`),
and those from DeepMind's code-verification under Apache 2.0 too
(`LICENSES/DeepMind-code-verification-LICENSE`, Copyright 2026 Google LLC).
See NOTICE.
