module

import Graken.Nasm.AsmText
import Graken.ByteCheck.Check
meta import Graken.ByteCheck.Check
import Kraken.X64.Parser
meta import Kraken.X64.Parser

/-!
# Each file's table part, from its own origin

`tests/nasm/asmtext/tables` is a set of two files that each have a table part. `lo.asm`'s is five bytes: a
word, `align 4`, a byte. `hi.asm`'s opens with `align 8` and holds an `align 16` after nine bytes. nasm lays
out each file's `.rodata` in its own object, from offset 0: `hi__x` is 16 bytes after `hi__tbl`, which is
where `hi`'s `[rdx+16]` reads it. The linker places each object's section at a multiple of its alignment
(16 for hi.asm's, 4 for lo.asm's). One offset across the set, as if the two files were one object (which is
how Doppio's `asm_text` lays out the tables of a set), would pad `align 8` with 3 bytes after lo.asm's 5 and
`align 16` with 15: `hi__x` 24 bytes after `hi__tbl`, and `[rdx+16]` would read padding, 0, where the linked
program reads 7.

`asm_text_nasm` declares each file's part as nasm lays it out, `tables.rodata.lo` and `tables.rodata.hi`.
These tests check:

- the reader's view of each part: its bytes, and its labels' offsets from its origin;
- in each of the linked files `tests/bytecheck/tables-gnu.elf`, `tables-lld-pie.elf` and `tables-lld-so.elf`
  (`tools/bytecheck/fixtures.sh`), every label of a part is where the part's origin and the reader's offset
  put it, the origin is a multiple of the part's alignment, and the file holds the part's bytes there;
- the byte check passes on these files;
- the negative: `tests/bytecheck/tables-one-object.elf` holds the two files as one object, whose `.rodata`
  nasm lays out with one offset across both. There hi.asm's part is not where its labels put it, and the
  byte check fails at its lines.
-/

open Lean Meta Kraken.X64 Graken.ByteCheck
open Graken.ByteCheck.Elf (hex)

namespace GrakenTests.Tables

asm_text_nasm tables from "../tests/nasm/asmtext/tables/MANIFEST" sha256 "009fd2ed9e508d1b2fd4fd1096dae15a41a15b0dd9908512384bc6d44881e940" allowed "../tools/asmread/allowed-instructions.tsv"

/-- A table part as a proof sees it: its bytes, and each label's offset from the part's origin. A label
takes no room, padding is its zero bytes, a word of `k` bytes is its number's `k` bytes, little-endian. -/
def view (p : Program) : Except String (List Nat × List (String × Nat)) := do
  let mut bytes : Array Nat := #[]
  let mut labels : Array (String × Nat) := #[]
  for d in p do
    match d with
    | .label l => labels := labels.push (l, bytes.size)
    | .byteArray a => bytes := bytes ++ a.toList.toArray.map (·.toNat)
    | .word k (.int64 v) => bytes := bytes ++ (leBytes k v.toInt).toArray
    | d => throw s!"a directive a table part does not hold: {repr d}"
  return (bytes.toList, labels.toList)

/-! The reader's view. hi.asm's part begins with its label: `align 8` (line 18) adds nothing at the part's
own origin, where one offset across the set added 3 bytes; `align 16` (line 22) adds 7, where it added 15. -/

#guard (view tables.rodata.lo).toOption == some ([0x34, 0x12, 0, 0, 0x56], [("lo__tbl", 0), ("lo__b", 4)])
#guard (view tables.rodata.hi).toOption ==
  some ([5, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0],
    [("hi__tbl", 0), ("hi__x", 16)])
#guard tables.rodata.hi.head? == some (Kraken.Directive.label "hi__tbl" : Directive)
#guard tables.rodataLines == [("lo.asm", 14), ("lo.asm", 15), ("lo.asm", 16), ("lo.asm", 17), ("lo.asm", 18),
  ("hi.asm", 19), ("hi.asm", 20), ("hi.asm", 21), ("hi.asm", 22), ("hi.asm", 23), ("hi.asm", 24),
  ("hi.asm", 25)]
#guard tables.rodataLabels == [("lo__tbl", 0), ("lo__b", 3), ("hi__tbl", 5), ("hi__x", 9)]

-- `rodata` joins the parts with nothing between them; the code is each file's own
example : tables.rodata = tables.rodata.lo ++ tables.rodata.hi := rfl
example : tables.code = tables.fn.lo ++ tables.fn.hi := rfl

/-- Each file's part, with the alignment its origin must have for the reader's padding to give the
alignments the file asks for: its largest `align` (nasm aligns the object's section to that, and to at least
4). -/
def parts : List (String × Program × Nat) := [("lo.asm", tables.rodata.lo, 4), ("hi.asm", tables.rodata.hi, 16)]

/-- **Where a part lies in a linked file**: its origin is its first label's symbol, less the label's offset.
The origin must be a multiple of `align`, every label of the part must have its symbol at the origin and its
offset, and the file must hold the part's bytes there, as the loader maps them. Each failure is listed. -/
def placed (f : Elf.File) (name : String) (p : Program) (align : Nat) : List String := Id.run do
  let .ok (bytes, labels) := view p | return [s!"FAIL {name}: the reader's part is no table"]
  let some (l0, o0) := labels.head? | return [s!"FAIL {name}: the part has no label"]
  let .ok s0 := f.symbol l0 | return [s!"FAIL {name}: no one symbol {l0}"]
  unless o0 ≤ s0.value do return [s!"FAIL {name}: {l0} is at {hex s0.value}, below its offset {o0}"]
  let origin := s0.value - o0
  let mut fails : Array String := #[]
  unless origin % align == 0 do
    fails := fails.push s!"FAIL {name}: the part's origin, where {l0} puts it, is {hex origin}, not a multiple of {align}"
  for (l, o) in labels do
    match f.symbol l with
    | .ok s =>
      unless s.value == origin + o do
        fails := fails.push s!"FAIL {name}: the symbol {l} is at {hex s.value}, the reader puts the label at {hex (origin + o)}"
    | .error e => fails := fails.push s!"FAIL {name}: {e}"
  match f.load origin bytes.length false ".rodata" with
  | .ok b =>
    let got := b.toList.map (·.toNat)
    unless got == bytes do
      fails := fails.push s!"FAIL {name}: at {hex origin} the file holds {hexBytes got}, the reader's part is {hexBytes bytes}"
  | .error e => fails := fails.push s!"FAIL {name}: {e}"
  if fails.isEmpty then
    let at_ := ", ".intercalate (labels.map fun (l, o) => s!"{l} at {hex (origin + o)}")
    return [s!"{name}: {bytes.length} bytes at {hex origin}, a multiple of {align}: {at_}, the reader's"]
  return fails.toList

/-- Every part's placement in the linked file `path`. -/
def placements (path : String) : IO String := do
  match Elf.parse (← IO.FS.readBinFile path) with
  | .error e => return s!"FAIL {e}"
  | .ok f => return "\n".intercalate (parts.flatMap fun (n, p, a) => placed f n p a)

/-- The byte check of the set in the linked file `path`, its MANIFEST pinned by the reader's `manifestSha`. -/
def check (path : String) : IO String := do
  match Elf.parse (← IO.FS.readBinFile path) with
  | .error e => return s!"FAIL {e}"
  | .ok f =>
    let r ← checkManifest f "tests/nasm/asmtext/tables/MANIFEST" "" (some tables.manifestSha) false
    return "\n".intercalate (r.out.push s!"{r.failures} {if r.failures == 1 then "failure" else "failures"}").toList

/-! Each file's own object, linked: every part where the reader puts it, and the byte check passes. -/

/--
info: lo.asm: 5 bytes at 0x4000f0, a multiple of 4: lo__tbl at 0x4000f0, lo__b at 0x4000f4, the reader's
hi.asm: 32 bytes at 0x400100, a multiple of 16: hi__tbl at 0x400100, hi__x at 0x400110, the reader's
-/
#guard_msgs in
run_meta do logInfo (← placements "tests/bytecheck/tables-gnu.elf")

/--
info: lo.asm: 5 bytes at 0x210, a multiple of 4: lo__tbl at 0x210, lo__b at 0x214, the reader's
hi.asm: 32 bytes at 0x220, a multiple of 16: hi__tbl at 0x220, hi__x at 0x230, the reader's
-/
#guard_msgs in
run_meta do logInfo (← placements "tests/bytecheck/tables-lld-pie.elf")

/--
info: lo.asm: 5 bytes at 0x260, a multiple of 4: lo__tbl at 0x260, lo__b at 0x264, the reader's
hi.asm: 32 bytes at 0x270, a multiple of 16: hi__tbl at 0x270, hi__x at 0x280, the reader's
-/
#guard_msgs in
run_meta do logInfo (← placements "tests/bytecheck/tables-lld-so.elf")

/--
info: tests/nasm/asmtext/tables/MANIFEST: sha256 009fd2ed9e508d1b2fd4fd1096dae15a41a15b0dd9908512384bc6d44881e940 (pinned), 2 files
tests/nasm/asmtext/tables/lo.asm: lo at 0x4000b0 (lo): 4 instructions, 17 bytes, and its table, 5 bytes at 0x4000f0, the proof's
tests/nasm/asmtext/tables/hi.asm: hi at 0x4000d0 (hi): 5 instructions, 22 bytes, and its table, 32 bytes at 0x400100, the proof's
0 failures
-/
#guard_msgs in
run_meta do logInfo (← check "tests/bytecheck/tables-gnu.elf")

/--
info: tests/nasm/asmtext/tables/MANIFEST: sha256 009fd2ed9e508d1b2fd4fd1096dae15a41a15b0dd9908512384bc6d44881e940 (pinned), 2 files
tests/nasm/asmtext/tables/lo.asm: lo at 0x1240 (lo): 4 instructions, 17 bytes, and its table, 5 bytes at 0x210, the proof's
tests/nasm/asmtext/tables/hi.asm: hi at 0x1260 (hi): 5 instructions, 22 bytes, and its table, 32 bytes at 0x220, the proof's
0 failures
-/
#guard_msgs in
run_meta do logInfo (← check "tests/bytecheck/tables-lld-pie.elf")

/--
info: tests/nasm/asmtext/tables/MANIFEST: sha256 009fd2ed9e508d1b2fd4fd1096dae15a41a15b0dd9908512384bc6d44881e940 (pinned), 2 files
tests/nasm/asmtext/tables/lo.asm: lo at 0x1290 (lo): 4 instructions, 17 bytes, and its table, 5 bytes at 0x260, the proof's
tests/nasm/asmtext/tables/hi.asm: hi at 0x12b0 (hi): 5 instructions, 22 bytes, and its table, 32 bytes at 0x270, the proof's
0 failures
-/
#guard_msgs in
run_meta do logInfo (← check "tests/bytecheck/tables-lld-so.elf")

/-! The negative: the two files as one object, whose `.rodata` nasm lays out with one offset across both, as
`asm_text` lays out the tables of a set. lo.asm's part, the first, is the same either way. hi.asm's begins 8
bytes into a 16-byte line, and its labels are 24 bytes apart: its part is not where its labels put it, and the
byte check fails at its table's lines and at the use of `hi__x`. -/

/--
info: lo.asm: 5 bytes at 0x4000e0, a multiple of 4: lo__tbl at 0x4000e0, lo__b at 0x4000e4, the reader's
FAIL hi.asm: the part's origin, where hi__tbl puts it, is 0x4000e8, not a multiple of 16
FAIL hi.asm: the symbol hi__x is at 0x400100, the reader puts the label at 0x4000f8
FAIL hi.asm: at 0x4000e8 the file holds 05 00 00 00 00 00 00 00 06 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 07 00 00 00 00 00 00 00, the reader's part is 05 00 00 00 00 00 00 00 06 00 00 00 00 00 00 00 07 00 00 00 00 00 00 00 08 00 00 00 00 00 00 00
-/
#guard_msgs in
run_meta do logInfo (← placements "tests/bytecheck/tables-one-object.elf")

/--
info: FAIL tests/nasm/asmtext/tables/hi.asm:12: the table, whose first use reaches it at 0x4000e8, has 'align 16', which does not hold there
FAIL tests/nasm/asmtext/tables/hi.asm:24: dq 7: the executable holds 00 00 00 00 00 00 00 00 at 0x4000f8, the file says 07 00 00 00 00 00 00 00 (the table is where line 12's use reaches)
FAIL tests/nasm/asmtext/tables/hi.asm:25: dq 8: the executable holds 07 00 00 00 00 00 00 00 at 0x400100, the file says 08 00 00 00 00 00 00 00 (the table is where line 12's use reaches)
FAIL tests/nasm/asmtext/tables/hi.asm: hi__x: a symbol hi__x of the executable is at 0x400100, inside the table, which puts the label at 0x4000f8
FAIL tests/nasm/asmtext/tables/hi.asm:15: add rax, [hi__x] at 0x4000cf [48 03 05 2a 00 00 00]: the bytes are add rax, QWORD PTR [rip+42]; the proof's instruction, its labels at their addresses, is add rax, QWORD PTR [rip+34]
5 failures
-/
#guard_msgs in
run_meta do
  let out ← check "tests/bytecheck/tables-one-object.elf"
  logInfo ("\n".intercalate ((out.splitOn "\n").filter fun l => l.startsWith "FAIL" || l.endsWith "failures"))

end GrakenTests.Tables
