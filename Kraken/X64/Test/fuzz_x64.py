#!/usr/bin/env python3
"""Batched differential fuzzer: runs random x86_64 sequences that Kraken deems deterministic
(krakenrunner_x64 --generate) on hardware (or Intel SDE) and compares with Kraken's prediction (--batch)."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Test"))
import asm_tests
from fuzz import make_parser, run_fuzzer

# The ISA extensions of the pool's instructions that an x86-64 processor may lack: each as /proc/cpuinfo
# names it (from CPUID, as the kernel enables it; asm_tests.CPU_FLAGS) and as GNU as's -march names it.
# Natively, the generator leaves out the instructions of those the host lacks (krakenrunner_x64
# --without): an instruction the processor lacks would end the run with SIGILL, or, for lzcnt and
# tzcnt, execute as bsr and bsf. Intel SDE's Granite Rapids (-gnr) has all of them.
EXTENSIONS = {
    "ssse3": "ssse3", "sse4_1": "sse4.1", "sse4_2": "sse4.2", "popcnt": "popcnt", "abm": "lzcnt",
    "bmi1": "bmi", "bmi2": "bmi2", "adx": "adx", "aes": "aes", "pclmulqdq": "pclmul", "sha_ni": "sha",
    "gfni": "gfni", "avx": "avx", "avx2": "avx2", "vaes": "vaes", "vpclmulqdq": "vpclmulqdq",
    "avx512f": "avx512f", "avx512bw": "avx512bw", "avx512dq": "avx512dq", "avx512vl": "avx512vl",
    "avx512_vbmi": "avx512vbmi",
}

# GFNI's legacy SSE forms, which Intel SDE 10.13.1 (tool/get-sde.sh) gets wrong: it clears bits 128 to 511
# of their destination (seen on a host without GFNI, where SDE emulates GFNI), which a legacy SSE
# instruction leaves as they are (the SDM's rule for legacy SSE forms), as Kraken does, and as SDE does for
# the other legacy forms it emulates (SHA's). Their VEX and EVEX forms, which clear those bits, SDE gets
# right. Under SDE the generator leaves these out; natively, on a host with GFNI, they run.
SDE_WRONG = ["gf2p8mulb", "gf2p8affineqb", "gf2p8affineinvqb"]

if __name__ == "__main__":
    p = make_parser(__doc__)
    p.add_argument("--avx512", action="store_true",
                   help="include AVX-512 instructions in the pool and seed zmm0..31")
    p.add_argument("--sde", action="store_true",
                   help="run generated binaries under Intel SDE (tool/sde/sde64 -gnr)")
    args = p.parse_args()
    if not asm_tests.NATIVE_X64:
        sys.exit("fuzz_x64.py runs its binaries on Linux on x86-64, natively or under Intel SDE.")
    generate_args = ["--avx512"] if args.avx512 else []
    if args.sde:
        if not asm_tests.SDE_RUNNER:
            sys.exit("SDE is required for --sde; run bash tool/get-sde.sh or put sde64 on PATH.")
        emu_cmd = (asm_tests.SDE_RUNNER, "-gnr", "--")
        generate_args += ["--exclude", ",".join(SDE_WRONG)]
        print(f"under Intel SDE: {' '.join(SDE_WRONG)} are left out of the pool (SDE gets them wrong)")
    else:
        if args.avx512 and not asm_tests.HAS_AVX512:
            sys.exit("Host CPU lacks AVX-512F; pass --sde to run AVX-512 fuzzing under Intel SDE.")
        emu_cmd = ()
        missing = [flag for flag in EXTENSIONS if flag not in asm_tests.CPU_FLAGS]
        if missing:
            generate_args += ["--without", ",".join(EXTENSIONS[flag] for flag in missing)]
            shown = [flag for flag in missing if args.avx512 or not flag.startswith("avx512")]
            if shown:
                print(f"the host lacks {' '.join(shown)}: their instructions are left out of the pool "
                      "(--sde runs them)")
    sys.exit(run_fuzzer(
        asm_tests, as_cmd=["as"], ld_cmd=["ld"], emu_cmd=emu_cmd,
        generate_args=tuple(generate_args),
        args=args,
    ))
