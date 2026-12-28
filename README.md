# goose-graken

Graken is the Lean proof stack for verified x86-64 assembly in Goose:
Kraken's semantics of x86-64 and AArch64 assembly, Doppio's program logic
over it (X86WP), Doppio's reader of pinned assembly files (AsmRead), and
Doppio's x86-64 byte decoder and SHA-256. It is an independent fork of
[Kraken](https://github.com/AeneasVerif/kraken), with those parts of
[Doppio](https://github.com/leanprover/doppio), copied with attribution
(NOTICE). It does not track either project, and is not affiliated with or
endorsed by either.

goose-goose emits x86-64 assembly, hiss translates the same Goose source to
Lean, and goose-lean's `asm/` proves that the emitted files meet hiss's
specifications, stepping through each file's own program in Kraken's
semantics with X86WP's rules. Graken is where those semantics, rules and
readers live.

## Where it comes from

| From | Commit | What | Licence |
|---|---|---|---|
| Kraken, github.com/AeneasVerif/kraken | `f354d1e3` (2026-12-22) | all of it, at its paths | MIT, `LICENSES/Kraken-LICENSE` |
| Doppio, github.com/leanprover/doppio | `519cff1` (2026-12-24) | `X86WP/`, `AsmRead/`, three `ConLecheStatement` modules, `Doppio/Bytes/Decode.lean`, `Sha256.lean` and `Sha256Fast.lean`, `tools/asmread/allowed-instructions.tsv`, at their paths | Apache 2.0, `LICENSES/Doppio-LICENSE` |

Kraken f354d1e3 is the commit Doppio builds X86WP against. Kraken's later
commits move its memory model to bytes (`Mem.loadBytes`, `BitVec.ofBytes`),
which X86WP's `Operand.lean` does not build with; Graken starts from
f354d1e3.

Every Lean module keeps its name (`Kraken.*`, `X86WP.*`, `AsmRead.*`,
`ConLecheStatement.*`, `Doppio.Bytes.*`), so a project that used Kraken and
a copy of X86WP moves to Graken without changing an import. The first
commit is Kraken's tree as it was at f354d1e3, the second adds Doppio's
files byte for byte, and NOTICE lists the few files changed since.

## What's in it

| Library | What |
|---|---|
| `Kraken` (`Kraken.*`) | x86-64 and AArch64: syntax, semantics, parsers and printers, separation logic, tactics, and Kraken's own tests and examples |
| `KrakenAArch64` | the root module of the AArch64 part |
| `X86WP` (`X86WP.*`) | the program logic over Kraken's x86-64 semantics: rules for instructions, calls and loops, contracts, the `xstep` tactic |
| `AsmRead` (`AsmRead.*`) | `asm_text`: reads the assembly files that a MANIFEST pins by SHA-256 through Kraken's parser, refuses any instruction form not marked `allowed` in a list such as `tools/asmread/allowed-instructions.tsv`, and declares their program |
| `ConLecheStatement` | `Heap`, `KrakenWP.Host` and `KrakenWP.Infix`, the statement modules X86WP imports |
| `Doppio` (`Doppio.Bytes.*`) | `Decode`: `decode` reads one x86-64 instruction from bytes into Kraken's syntax, with its length (trusted: written from the Intel and AMD manuals). `Sha256`: SHA-256 as a function Lean's kernel computes, with its test vectors. `Sha256Fast`: a check the kernel runs on a 3 MB file in about a second, proved to agree with `Sha256` |

Kraken's executables: `krakenrunner_x64` and `krakenrunner_aarch64` run a
program in Kraken's semantics and drive its fuzzers, and `att2intel` prints
AT&T assembly as Intel syntax.

## Building

```bash
lake build              # every library and executable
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
program of the hardware corpus), `Kraken/BugRepros/` and the examples.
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
ubuntu-latest.

## Plans

Next come a reader for NASM-syntax assembly beside AsmRead's AT&T one (N1),
and a check that a binary's bytes decode, by `Doppio.Bytes.decode`, to the
program that was proved (A5).

Kraken's README is kept as `docs/kraken/README.md`, and `GUIDELINES.md` is
its guide to the design of the semantics.

## License

Apache 2.0 (LICENSE). The files from Kraken also carry Kraken's MIT licence
(`LICENSES/Kraken-LICENSE`); those from Doppio come under Apache 2.0
(`LICENSES/Doppio-LICENSE`, with `LICENSES/Doppio-THIRD-PARTY-NOTICES.md`).
See NOTICE.
