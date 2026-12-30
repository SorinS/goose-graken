module

import Graken.ByteCheck.Check
meta import Graken.ByteCheck.Check
import Lean.Meta.Basic

/-!
# The byte check (A5) against linked files

`tests/bytecheck/*.elf` (`tools/bytecheck/fixtures.sh`, from nasm 3.02, GNU ld 2.47 and lld 23; the versions in
`tests/bytecheck/VERSIONS`) each link six sets of NASM files: `tests/nasm/asmtext`'s `twins` (a table with its
alignments, a loop, a call inside the set), `line` (the same with `%line` lines, its names prefixed `line_`),
`local` (a NASM local label) and `open` (a call and a tail call outside the file), and goose-goose's `grid_cell`
pair (the cold panic path calling the C runtime's routine) and `hash_rounds` loop, as goose-lean's `asm/link`
assembles them (prefixed `grid_cell_` and `hash_rounds_`). GNU ld writes an executable whose one read-execute
segment holds `.rodata` too; lld a position-independent executable, and a shared object with `-Bsymbolic`, as
goose run's JIT library is linked.

The check must find every file's instructions and tables in all three; must refuse the stripped executable and
the one whose dynamic section allows the loader to patch its code (`DT_TEXTREL`); and must fail, naming the line,
on each corruption of the GNU executable below, made here in memory: a byte of an instruction, a call pointed at
another function, a jump's distance, a byte of a table, the RIP-relative use that places a table, the code's
segment made writable, and a MANIFEST that is not the one pinned.
-/

open Lean Meta Graken.ByteCheck

/-- The sets the fixtures link: each MANIFEST, with the prefix of its files' global and extern names. -/
def sets : List (String × String) := [
  ("tests/nasm/asmtext/twins/MANIFEST-nasm", ""),
  ("tests/nasm/asmtext/line/MANIFEST", "line_"),
  ("tests/nasm/asmtext/local/MANIFEST", ""),
  ("tests/nasm/asmtext/open/MANIFEST-nasm", ""),
  ("tests/bytecheck/grid_cell/MANIFEST", "grid_cell_"),
  ("tests/bytecheck/hash_rounds/MANIFEST", "hash_rounds_")]

/-- The check of a file's bytes against every set: what it prints (only its failures, if `fails`), and how many
failures it found. -/
def report (bytes : ByteArray) (fails : Bool := false) : IO String := do
  match Elf.parse bytes with
  | .error e => return s!"FAIL {e}"
  | .ok f =>
    let mut out : Array String := #[]
    let mut n := 0
    for (m, p) in sets do
      let r ← checkManifest f m p none false
      out := out ++ (if fails then r.out.filter (·.startsWith "FAIL") else r.out)
      n := n + r.failures
    return "\n".intercalate (out.push s!"{n} {if n == 1 then "failure" else "failures"}").toList

/-- Where the bytes `pat` first occur in `b`. -/
def find (b : ByteArray) (pat : List UInt8) : Nat :=
  ((List.range (b.size + 1 - pat.length)).find? fun i =>
    (List.range pat.length).all fun j => b.get! (i + j) == pat[j]!).getD b.size

/-- `b` with the `n` bytes at `i` the little-endian bytes of `v`. -/
def setLE (b : ByteArray) (i n : Nat) (v : Int) : ByteArray :=
  (leBytes n v).zipIdx.foldl (fun b (x, j) => b.set! (i + j) x.toUInt8) b

/-- The address the executable's segments put the byte of the file at `off`. -/
def addrOf (f : Elf.File) (off : Nat) : Nat :=
  ((f.loads.find? fun p => p.offset ≤ off && off < p.offset + p.filesz).map fun p => p.vaddr + (off - p.offset)).getD 0

def gnu : IO ByteArray := IO.FS.readBinFile "tests/bytecheck/gnu.elf"

/--
info: tests/nasm/asmtext/twins/MANIFEST-nasm: sha256 ee02919819a30bf01d727012c1fcf979a22d3f1ecd2fc63edcbc181137668544 (no pin given), 3 files
tests/nasm/asmtext/twins/add3.asm: add3 at 0x400110 (add3): 2 instructions, 5 bytes, the proof's
tests/nasm/asmtext/twins/qr_step.asm: gg_function_1 at 0x400120 (gg_function_1): 10 instructions, 22 bytes, the proof's
tests/nasm/asmtext/twins/sum4.asm: sum4 at 0x400140 (sum4): 14 instructions, 55 bytes, and its table, 40 bytes at 0x400290, the proof's
tests/nasm/asmtext/line/MANIFEST: sha256 2cde1b7f59e99e1d04286f42fb6c0b64fe4134d813e4505c0a730918987e0c75 (no pin given), 3 files, their global and extern names prefixed line_
tests/nasm/asmtext/line/add3.asm: add3 at 0x400180 (line_add3): 2 instructions, 5 bytes, the proof's
tests/nasm/asmtext/line/qr_step.asm: gg_function_1 at 0x400190 (line_gg_function_1): 10 instructions, 22 bytes, the proof's
tests/nasm/asmtext/line/sum4.asm: sum4 at 0x4001b0 (line_sum4): 14 instructions, 55 bytes, and its table, 40 bytes at 0x4002b8, the proof's
tests/nasm/asmtext/local/MANIFEST: sha256 89e46db079e3e49fa23b6eb4ba2477e134b618e282f13563cbba89586a23eb24 (no pin given), 1 file
tests/nasm/asmtext/local/count.asm: count at 0x4001f0 (count): 5 instructions, 10 bytes, the proof's
tests/nasm/asmtext/open/MANIFEST-nasm: sha256 6d6e6e057aaabd183064922d48e920d0deaeacd70128801a921f02c7a7133d2a (no pin given), 1 file
tests/nasm/asmtext/open/caller.asm: caller at 0x400200 (caller): 2 instructions, 10 bytes, the proof's
  extern ext: ext at 0x4000fa
tests/bytecheck/grid_cell/MANIFEST: sha256 b15ee4416c0a2578d0fd7c0b6d5b56c4330f2e71fc20bbd874a82d76bc6a10d9 (no pin given), 2 files, their global and extern names prefixed grid_cell_
tests/bytecheck/grid_cell/grid_cell.asm: gg_function_1 at 0x400210 (grid_cell_gg_function_1): 26 instructions, 41 bytes, the proof's
  extern gg_asm_division_by_zero: grid_cell_gg_asm_division_by_zero at 0x4000fb
tests/bytecheck/grid_cell/grid_cell_at.asm: gg_function_2 at 0x400240 (grid_cell_gg_function_2): 22 instructions, 41 bytes, the proof's
  extern gg_asm_division_by_zero: grid_cell_gg_asm_division_by_zero at 0x4000fb
tests/bytecheck/hash_rounds/MANIFEST: sha256 1289fa000ddc47104c8a66b0228ebc3e69cb9c081c54ed4ca1911e466477ce7f (no pin given), 1 file, their global and extern names prefixed hash_rounds_
tests/bytecheck/hash_rounds/hash_rounds.asm: gg_function_1 at 0x400270 (hash_rounds_gg_function_1): 10 instructions, 29 bytes, the proof's
0 failures
-/
#guard_msgs in
run_meta do logInfo (← report (← gnu))

/--
info: tests/nasm/asmtext/twins/MANIFEST-nasm: sha256 ee02919819a30bf01d727012c1fcf979a22d3f1ecd2fc63edcbc181137668544 (no pin given), 3 files
tests/nasm/asmtext/twins/add3.asm: add3 at 0x12c0 (add3): 2 instructions, 5 bytes, the proof's
tests/nasm/asmtext/twins/qr_step.asm: gg_function_1 at 0x12d0 (gg_function_1): 10 instructions, 22 bytes, the proof's
tests/nasm/asmtext/twins/sum4.asm: sum4 at 0x12f0 (sum4): 14 instructions, 55 bytes, and its table, 40 bytes at 0x210, the proof's
tests/nasm/asmtext/line/MANIFEST: sha256 2cde1b7f59e99e1d04286f42fb6c0b64fe4134d813e4505c0a730918987e0c75 (no pin given), 3 files, their global and extern names prefixed line_
tests/nasm/asmtext/line/add3.asm: add3 at 0x1330 (line_add3): 2 instructions, 5 bytes, the proof's
tests/nasm/asmtext/line/qr_step.asm: gg_function_1 at 0x1340 (line_gg_function_1): 10 instructions, 22 bytes, the proof's
tests/nasm/asmtext/line/sum4.asm: sum4 at 0x1360 (line_sum4): 14 instructions, 55 bytes, and its table, 40 bytes at 0x238, the proof's
tests/nasm/asmtext/local/MANIFEST: sha256 89e46db079e3e49fa23b6eb4ba2477e134b618e282f13563cbba89586a23eb24 (no pin given), 1 file
tests/nasm/asmtext/local/count.asm: count at 0x13a0 (count): 5 instructions, 10 bytes, the proof's
tests/nasm/asmtext/open/MANIFEST-nasm: sha256 6d6e6e057aaabd183064922d48e920d0deaeacd70128801a921f02c7a7133d2a (no pin given), 1 file
tests/nasm/asmtext/open/caller.asm: caller at 0x13b0 (caller): 2 instructions, 10 bytes, the proof's
  extern ext: ext at 0x12aa
tests/bytecheck/grid_cell/MANIFEST: sha256 b15ee4416c0a2578d0fd7c0b6d5b56c4330f2e71fc20bbd874a82d76bc6a10d9 (no pin given), 2 files, their global and extern names prefixed grid_cell_
tests/bytecheck/grid_cell/grid_cell.asm: gg_function_1 at 0x13c0 (grid_cell_gg_function_1): 26 instructions, 41 bytes, the proof's
  extern gg_asm_division_by_zero: grid_cell_gg_asm_division_by_zero at 0x12ab
tests/bytecheck/grid_cell/grid_cell_at.asm: gg_function_2 at 0x13f0 (grid_cell_gg_function_2): 22 instructions, 41 bytes, the proof's
  extern gg_asm_division_by_zero: grid_cell_gg_asm_division_by_zero at 0x12ab
tests/bytecheck/hash_rounds/MANIFEST: sha256 1289fa000ddc47104c8a66b0228ebc3e69cb9c081c54ed4ca1911e466477ce7f (no pin given), 1 file, their global and extern names prefixed hash_rounds_
tests/bytecheck/hash_rounds/hash_rounds.asm: gg_function_1 at 0x1420 (hash_rounds_gg_function_1): 10 instructions, 29 bytes, the proof's
0 failures
-/
#guard_msgs in
run_meta do logInfo (← report (← IO.FS.readBinFile "tests/bytecheck/lld-pie.elf"))

/-- info: 0 failures -/
#guard_msgs in
run_meta do logInfo (← report (← IO.FS.readBinFile "tests/bytecheck/lld-so.elf") (fails := true))

/-- info: FAIL 0 symbol tables (SHT_SYMTAB), not one: a stripped file names no function -/
#guard_msgs in
run_meta do logInfo (← report (← IO.FS.readBinFile "tests/bytecheck/gnu-stripped.elf"))

/-- info: FAIL the dynamic section's DT_FLAGS has DF_TEXTREL: the loader may patch read-only segments -/
#guard_msgs in
run_meta do logInfo (← report (← IO.FS.readBinFile "tests/bytecheck/lld-textrel.elf"))

-- A byte of an instruction: grid_cell.asm's `shl eax, 16` (c1 e0 10, before `or eax, edx`, `nop`, `ret`)
-- shifts by 17.
/--
info: FAIL tests/bytecheck/grid_cell/grid_cell.asm:13: shl eax, 16 at 0x40021a [c1 e0 11]: the bytes are shl eax, 17; the proof's instruction, its labels at their addresses, is shl eax, 16
1 failure
-/
#guard_msgs in
run_meta do
  let b ← gnu
  let i := find b [0xc1, 0xe0, 0x10, 0x09, 0xd0, 0x90, 0xc3]
  logInfo (← report (b.set! (i + 2) 0x11) (fails := true))

-- A call pointed elsewhere: grid_cell.asm's call of the panic routine (`sub rsp, 8`, then e8 and its
-- distance) made to call `ext`.
/--
info: FAIL tests/bytecheck/grid_cell/grid_cell.asm:34: call gg_asm_division_by_zero at 0x400234 [e8 c1 fe ff ff]: it lands on 0x4000fa (ext), not on grid_cell_gg_asm_division_by_zero at 0x4000fb
1 failure
-/
#guard_msgs in
run_meta do
  let b ← gnu
  let .ok f := Elf.parse b | throwError "gnu.elf"
  let .ok ext := f.symbol "ext" | throwError "ext"
  let i := find b [0x48, 0x83, 0xec, 0x08, 0xe8] + 4
  logInfo (← report (setLE b (i + 1) 4 (ext.value - (addrOf f i + 5))) (fails := true))

-- A jump's distance: hash_rounds.asm's `jne .L1` (75 ec, after `add rdi, -1`) one byte short.
/--
info: FAIL tests/bytecheck/hash_rounds/hash_rounds.asm:15: jne .L1 at 0x40028a [75 ed]: it lands on 0x400279, not on gg_function_1.L1 at 0x400278
1 failure
-/
#guard_msgs in
run_meta do
  let b ← gnu
  let i := find b [0x48, 0x83, 0xc7, 0xff, 0x75, 0xec, 0xc3]
  logInfo (← report (b.set! (i + 5) 0xed) (fails := true))

-- A byte of a table: twins/sum4.asm's `dq 2`, the first place its table's bytes occur.
/--
info: FAIL tests/nasm/asmtext/twins/sum4.asm:28: dq 2: the executable holds 03 00 00 00 00 00 00 00 at 0x400298, the file says 02 00 00 00 00 00 00 00 (the table is where line 9's use reaches)
1 failure
-/
#guard_msgs in
run_meta do
  let b ← gnu
  let i := find b [1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 5, 0, 6]
  logInfo (← report (b.set! (i + 8) 3) (fails := true))

-- The use that places a table: twins/sum4.asm's `lea rdx, [sum4__tbl]` reaches 8 bytes further, so the table's
-- bytes are looked for there, and found to be others; line/sum4.asm's table begins inside that span, and the
-- local symbols of its labels, which have the same names, are not where this table would put them.
/--
info: FAIL tests/nasm/asmtext/twins/sum4.asm:27: dq 1: the executable holds 02 00 00 00 00 00 00 00 at 0x400298, the file says 01 00 00 00 00 00 00 00 (the table is where line 9's use reaches)
FAIL tests/nasm/asmtext/twins/sum4.asm:28: dq 2: the executable holds 03 00 00 00 04 00 00 00 at 0x4002a0, the file says 02 00 00 00 00 00 00 00 (the table is where line 9's use reaches)
FAIL tests/nasm/asmtext/twins/sum4.asm:29: dd 3: the executable holds 05 00 06 00 at 0x4002a8, the file says 03 00 00 00 (the table is where line 9's use reaches)
FAIL tests/nasm/asmtext/twins/sum4.asm:30: dd 4: the executable holds 00 00 00 00 at 0x4002ac, the file says 04 00 00 00 (the table is where line 9's use reaches)
FAIL tests/nasm/asmtext/twins/sum4.asm:31: dw 5: the executable holds ff ff at 0x4002b0, the file says 05 00 (the table is where line 9's use reaches)
FAIL tests/nasm/asmtext/twins/sum4.asm:32: db 6: the executable holds ff at 0x4002b2, the file says 06 (the table is where line 9's use reaches)
FAIL tests/nasm/asmtext/twins/sum4.asm:33: align 8, db 0: the executable holds ff ff ff ff ff at 0x4002b3, the file says 00 00 00 00 00 (the table is where line 9's use reaches)
FAIL tests/nasm/asmtext/twins/sum4.asm:36: dq -1: the executable holds 01 00 00 00 00 00 00 00 at 0x4002b8, the file says ff ff ff ff ff ff ff ff (the table is where line 9's use reaches)
FAIL tests/nasm/asmtext/twins/sum4.asm: sum4__tbl: a symbol sum4__tbl of the executable is at 0x4002b8, inside the table, which puts the label at 0x400298
FAIL tests/nasm/asmtext/twins/sum4.asm: tab: a symbol tab of the executable is at 0x4002b0, inside the table, which puts the label at 0x4002b8
10 failures
-/
#guard_msgs in
run_meta do
  let b ← gnu
  let i := find b [0x48, 0x8d, 0x15]
  logInfo (← report (setLE b (i + 3) 4 (322 + 8)) (fails := true))

-- The code's segment made writable: the PT_LOAD segment that is executable gets PF_W. Every file's code is in it.
/--
info: FAIL tests/nasm/asmtext/twins/add3.asm:7: lea rax, [rdi+3]: the PT_LOAD segment at 0x400000 that maps 0x400110..0x40011f is writable, executable: want readable, not writable, executable
FAIL tests/nasm/asmtext/twins/qr_step.asm:5: mov edi, edi: the PT_LOAD segment at 0x400000 that maps 0x400120..0x40012f is writable, executable: want readable, not writable, executable
FAIL tests/nasm/asmtext/twins/sum4.asm:7: xor eax, eax: the PT_LOAD segment at 0x400000 that maps 0x400140..0x40014f is writable, executable: want readable, not writable, executable
FAIL tests/nasm/asmtext/line/add3.asm:9: lea rax, [rdi+3]: the PT_LOAD segment at 0x400000 that maps 0x400180..0x40018f is writable, executable: want readable, not writable, executable
FAIL tests/nasm/asmtext/line/qr_step.asm:7: mov edi, edi: the PT_LOAD segment at 0x400000 that maps 0x400190..0x40019f is writable, executable: want readable, not writable, executable
FAIL tests/nasm/asmtext/line/sum4.asm:8: xor eax, eax: the PT_LOAD segment at 0x400000 that maps 0x4001b0..0x4001bf is writable, executable: want readable, not writable, executable
FAIL tests/nasm/asmtext/local/count.asm:5: xor eax, eax: the PT_LOAD segment at 0x400000 that maps 0x4001f0..0x4001ff is writable, executable: want readable, not writable, executable
FAIL tests/nasm/asmtext/open/caller.asm:5: call ext: the PT_LOAD segment at 0x400000 that maps 0x400200..0x40020f is writable, executable: want readable, not writable, executable
FAIL tests/bytecheck/grid_cell/grid_cell.asm:7: test esi, esi: the PT_LOAD segment at 0x400000 that maps 0x400210..0x40021f is writable, executable: want readable, not writable, executable
FAIL tests/bytecheck/grid_cell/grid_cell_at.asm:7: mov r8, rdx: the PT_LOAD segment at 0x400000 that maps 0x400240..0x40024f is writable, executable: want readable, not writable, executable
FAIL tests/bytecheck/hash_rounds/hash_rounds.asm:6: mov rax, rsi: the PT_LOAD segment at 0x400000 that maps 0x400270..0x40027f is writable, executable: want readable, not writable, executable
11 failures
-/
#guard_msgs in
run_meta do
  let b ← gnu
  let phoff := ((List.range 8).foldr (fun j acc => acc * 256 + (b.get! (32 + j)).toNat) 0)
  let flags := phoff + 4  -- the first program header, the one PT_LOAD of GNU ld's executable
  logInfo (← report (b.set! flags (b.get! flags ||| 2)) (fails := true))

/--
info: FAIL tests/bytecheck/hash_rounds/MANIFEST: its sha256 is 1289fa000ddc47104c8a66b0228ebc3e69cb9c081c54ed4ca1911e466477ce7f, the pin says 0000000000000000000000000000000000000000000000000000000000000000
-/
#guard_msgs in
run_meta do
  let .ok f := Elf.parse (← gnu) | throwError "gnu.elf"
  let r ← checkManifest f "tests/bytecheck/hash_rounds/MANIFEST" "hash_rounds_" (some (String.ofList (List.replicate 64 '0'))) false
  logInfo ("\n".intercalate r.out.toList)
