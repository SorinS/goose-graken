module

import Graken.ByteCheck.Check

/-!
# `byte_check`: Graken's byte check (A5)

    byte_check [-v] EXECUTABLE ([--prefix P] [--sha256 H] MANIFEST)...

checks that the bytes of every function of the NASM files each MANIFEST pins, as they sit in the linked x86-64
ELF file EXECUTABLE (an executable, a position-independent executable or a shared object), decode to exactly the
instructions its proof is about (`Graken.ByteCheck.Check`). `--prefix P` says that the assembler put `P` before
the global and extern names of the next MANIFEST's files (nasm's and goose-asm's `--prefix`); `--sha256 H` that
the next MANIFEST's SHA-256 must be `H`, the pin of the proof's `asm_text_nasm` line. `-v` prints every
instruction with its address and bytes. Prints a line for each file, and `FAIL` and the file's line, with why,
for each failure; exits with 0 if there is none, 1 if there is one, 2 on a bad command line.
-/

open Graken.ByteCheck

def usage : String :=
  "usage: byte_check [-v] EXECUTABLE ([--prefix P] [--sha256 H] MANIFEST)..."

/-- The MANIFESTs, each with its prefix and pin. -/
def groups : List String → String → Option String → Except String (List (String × String × Option String))
  | [], "", none => pure []
  | [], _, _ => throw "--prefix or --sha256 without a MANIFEST after it"
  | "--prefix" :: p :: rest, _, pin => groups rest p pin
  | "--sha256" :: h :: rest, p, _ => groups rest p (some h)
  | ["--prefix"], _, _ | ["--sha256"], _, _ => throw "--prefix and --sha256 take a value"
  | m :: rest, p, pin => do
    if m.startsWith "-" then throw s!"unknown option {m}"
    return (m, p, pin) :: (← groups rest "" none)

public def main (args : List String) : IO UInt32 := do
  let (verbose, args) := match args with
    | "-v" :: rest => (true, rest)
    | a => (false, a)
  let some exe := args.head? | IO.eprintln usage; return 2
  let gs ← match groups args.tail "" none with
    | .ok [] => IO.eprintln s!"{usage}\nno MANIFEST given"; return 2
    | .ok gs => pure gs
    | .error e => IO.eprintln s!"{usage}\n{e}"; return 2
  let bytes ← try IO.FS.readBinFile exe catch e => IO.println s!"FAIL {exe}: {e}"; return 1
  let f ← match Elf.parse bytes with
    | .ok f => pure f
    | .error e => IO.println s!"FAIL {exe}: {e}"; return 1
  IO.println s!"{exe}: ELF64 x86-64, {if f.type == 2 then "an executable (ET_EXEC)" else "position-independent (ET_DYN)"}, {f.symbols.size} symbols"
  let mut failures := 0
  for (m, p, pin) in gs do
    let r ← try checkManifest f m p pin verbose catch e => pure (Report.fail {} s!"{m}: {e}")
    for l in r.out do IO.println l
    failures := failures + r.failures
  if failures == 0 then
    IO.println s!"byte_check: {exe}: every instruction of the files is the proof's, at its place, and every table byte for byte"
    return 0
  IO.println s!"byte_check: {exe}: {failures} {if failures == 1 then "failure" else "failures"}"
  return 1
