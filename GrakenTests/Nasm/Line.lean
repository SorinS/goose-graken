module

import GrakenTests.Nasm.Support
meta import GrakenTests.Nasm.Support

/-!
# Lines

The reader's lines are the text between line feeds, and each must be one line to nasm too. nasm joins the
next line to a line that ends in `\`, before it removes comments, and ends a line at a carriage return, a
NUL or a ^Z; the reader refuses such lines, or it would read an instruction nasm does not assemble, or
miss one nasm does. Each text below is given with the bytes nasm 3.02 writes for it (`-f bin`).
-/

open Lean Meta Graken.Nasm

namespace GrakenTests.Nasm.LineTest

/-- The reader's verdict on a text: the number of directives it reads, or its error. -/
def verdict (text : String) : String :=
  match parseProgram text with
  | .ok p => s!"reads {p.length} directives"
  | .error e => e

/-- Texts, with what nasm makes of them. -/
def physical : List (String × String) := [
  ("bits 64\n; a note \\\nmov eax, 1\nret", "c3: mov eax, 1 is in the comment"),
  ("bits 64\nnop ; a note \\\nmov eax, 1\nret", "90 c3: mov eax, 1 is in the comment"),
  ("bits 64\n; a note\rmov eax, 1\nret", "b8 01 00 00 00 c3: the line ends at the carriage return"),
  ("bits 64\n; a note\x00mov eax, 1\nret", "b8 01 00 00 00 c3: the line ends at the NUL"),
  ("bits 64\n; a note\x1amov eax, 1\nret", "b8 01 00 00 00 c3: the line ends at the ^Z"),
  ("bits 64\nmov eax, 1\r\nret\r", "b8 01 00 00 00 c3: a line feed after a carriage return is the same line end"),
  ("bits 64\n; a \\ note, and a blank after the last \\ \nmov eax, 1\nret", "b8 01 00 00 00 c3: no line ends in \\"),
  ("bits 64\nmov eax, '\\'\nret", "b8 5c 00 00 00 c3: the line ends in a quote")]

/--
info: bits 64⏎; a note \⏎mov eax, 1⏎ret
  nasm: c3: mov eax, 1 is in the comment
  reader: line 2: the line ends in '\', which joins the next line to it in nasm, even to a comment: the reader reads one line at a time
bits 64⏎nop ; a note \⏎mov eax, 1⏎ret
  nasm: 90 c3: mov eax, 1 is in the comment
  reader: line 2: the line ends in '\', which joins the next line to it in nasm, even to a comment: the reader reads one line at a time
bits 64⏎; a note␍mov eax, 1⏎ret
  nasm: b8 01 00 00 00 c3: the line ends at the carriage return
  reader: line 2: a carriage return, NUL or ^Z, at which nasm ends a line (the reader's lines end at line feeds only)
bits 64⏎; a note␀mov eax, 1⏎ret
  nasm: b8 01 00 00 00 c3: the line ends at the NUL
  reader: line 2: a carriage return, NUL or ^Z, at which nasm ends a line (the reader's lines end at line feeds only)
bits 64⏎; a note␚mov eax, 1⏎ret
  nasm: b8 01 00 00 00 c3: the line ends at the ^Z
  reader: line 2: a carriage return, NUL or ^Z, at which nasm ends a line (the reader's lines end at line feeds only)
bits 64⏎mov eax, 1␍⏎ret␍
  nasm: b8 01 00 00 00 c3: a line feed after a carriage return is the same line end
  reader: line 2: a carriage return, NUL or ^Z, at which nasm ends a line (the reader's lines end at line feeds only)
bits 64⏎; a \ note, and a blank after the last \ ⏎mov eax, 1⏎ret
  nasm: b8 01 00 00 00 c3: no line ends in \
  reader: reads 2 directives
bits 64⏎mov eax, '\'⏎ret
  nasm: b8 5c 00 00 00 c3: the line ends in a quote
  reader: reads 2 directives
-/
#guard_msgs in
run_meta do
  let shown (s : String) : String :=
    String.ofList (s.toList.map fun c =>
      if c == '\n' then '⏎' else if c == '\r' then '␍' else if c == '\x00' then '␀'
      else if c == '\x1a' then '␚' else c)
  logInfo m!"{"\n".intercalate (physical.map fun (t, nasm) => s!"{shown t}\n  nasm: {nasm}\n  reader: {verdict t}")}"

/-! ## `%line`

The forms of `%line N[+M] [file]` the reader takes, each with what it reads: the line number, the
increment (1 unless `+M` is written) and the file name. Given each form and two instructions after it,
nasm 3.02 writes a DWARF line table (`-g -F dwarf`) that names this file (the `.asm` file's own if none)
and puts the instructions at lines `N + M` and `N + 2M`. To the reader each is an empty line. -/

def forms : List (String × LineDirective) := [
  ("%line 5", { line := 5 }),
  ("%line 5+0 qr_step.goose", { line := 5, inc := 0, file := some "qr_step.goose" }),
  ("%line 12+1 src/goose/qr_step.goose", { line := 12, inc := 1, file := some "src/goose/qr_step.goose" }),
  ("%LINE 7+2 \"a b.goose\"", { line := 7, inc := 2, file := some "a b.goose" }),
  ("  %Line 8 'q;x.goose' ; a comment", { line := 8, file := some "q;x.goose" }),
  ("\t%line\t9+0\tC:\\src\\f.goose", { line := 9, inc := 0, file := some "C:\\src\\f.goose" }),
  ("%line 007+010 dir/sub  dir/f.goose  ; blanks", { line := 7, inc := 10, file := some "dir/sub dir/f.goose" }),
  ("%line 0", { line := 0 }),
  ("%line 2147483647+0 1.goose", { line := 2147483647, inc := 0, file := some "1.goose" })]

/-- The `%line` directive the reader takes from a line, if it takes one. -/
def directiveOf (l : String) : Option LineDirective :=
  match lineDirective? (stripComment l.toList) with
  | some (.ok d) => some d
  | _ => none

#guard forms.all fun (l, d) => directiveOf l == some d
#guard forms.all fun (l, _) => match lexLine l with | .ok [] => true | _ => false
#guard forms.all fun (l, _) => match parseProgram ("bits 64\n" ++ l ++ "\nret") with | .ok [_] => true | _ => false

/-! The preprocessor's other directives stay refused, `%line`'s look-alikes too. -/

/--
info: %define LINE 5: '%' (the preprocessor but '%line', and nasm's % and %% operators) is not supported
%include "qr.inc": '%' (the preprocessor but '%line', and nasm's % and %% operators) is not supported
%if 1: '%' (the preprocessor but '%line', and nasm's % and %% operators) is not supported
%lines 5: '%' (the preprocessor but '%line', and nasm's % and %% operators) is not supported
%line.5 x: '%' (the preprocessor but '%line', and nasm's % and %% operators) is not supported
mov eax, 7 % 2: '%' (the preprocessor but '%line', and nasm's % and %% operators) is not supported
-/
#guard_msgs in
run_meta logInfo m!"{"\n".intercalate (["%define LINE 5", "%include \"qr.inc\"", "%if 1", "%lines 5",
  "%line.5 x", "mov eax, 7 % 2"].map fun l => s!"{l}: {verdict ("bits 64\n" ++ l) |>.replace "line 2: " ""}")}"

/-! The reader's line numbers are the text's own lines, whatever `%line` says: in `readText`, and in its
errors. -/

#guard match readText "bits 64\n%line 100+0 qr_step.goose\nret\n%line 200+0 qr_step.goose\nret" with
  | .ok items => items.map (·.1) == #[1, 3, 5]
  | .error _ => false

/--
info: line 4: the operation size of 'inc' is not specified: write byte, word, dword or qword on the memory operand
-/
#guard_msgs in
run_meta logInfo (verdict "bits 64\n%line 100+0 qr_step.goose\n%line 200+0 qr_step.goose\ninc [rax]\nret")

/-! ## Files with `%line` lines

`tests/nasm/line/goose.asm` has two functions as goose-goose writes them, with `%line` lines before the
instructions of each Goose line, on the first line, between a label and its instruction, two in a row, in
the table part and on the last line; `forms.asm` has every form above, each before an instruction; and
`tests/nasm/asmtext/line` holds the files of `asm_text_nasm`'s test with `%line` lines (`AsmText.lean`).
Each file, read with its `%line` lines and without them (dropped as text: each line that begins with
`%line` after blanks), must give the same items, the same program and the same AT&T lines, and Kraken's
parser must read those lines (but bytes, which `asm_text_nasm` reads with AsmRead's `byteWord`) as that
program; and the line number of each item, read with the `%line` lines, is the line it stands on in the
file. -/

/-- The files with `%line` lines. -/
def lineFiles : List String := ["tests/nasm/line/goose.asm", "tests/nasm/line/forms.asm",
  "tests/nasm/asmtext/line/add3.asm", "tests/nasm/asmtext/line/qr_step.asm", "tests/nasm/asmtext/line/sum4.asm"]

/-- A line that begins with `%line` after blanks. -/
def isLineLine (l : String) : Bool :=
  ((l.toList.dropWhile (fun c => c == ' ' || c == '\t')).take 5).map Char.toLower == "%line".toList

/-- The lines of a text, with their numbers from 1. -/
def numbered (text : String) : List (Nat × String) :=
  let ls := text.splitOn "\n"
  ((List.range ls.length).zip ls).map fun (i, l) => (i + 1, l)

/-- The AT&T line of an item that has a Kraken directive, as `asm_text_nasm` hands it to Kraken's
parser: `Graken.Nasm.ATT`'s spelling of an instruction or a data word. -/
def attOf : Item → Option String
  | .label n => some (n ++ ":")
  | .instr i => some (ATT.attLine i)
  | .word k c => some (ATT.dataLine k c)
  | .align n f => some s!".align {n}, {f}"
  | _ => none

/-- A file read with and without its `%line` lines, or what differs. -/
def checkFile (path : String) : MetaM String := do
  let text ← IO.FS.readFile path
  let kept := (numbered text).filter (!isLineLine ·.2)
  let plain := "\n".intercalate (kept.map (·.2))
  let withLines ← match readText text with
    | .ok r => pure r
    | .error e => throwError "{path}: {e}"
  let without ← match readText plain with
    | .ok r => pure r
    | .error e => throwError "{path} without its %line lines: {e}"
  unless withLines.map (·.2) == without.map (·.2) do throwError "{path}: the items differ"
  let some prog := (parseProgram text).toOption | throwError "{path}: no program"
  unless (parseProgram plain).toOption == some prog do throwError "{path}: the programs differ"
  let att := "\n".intercalate (withLines.toList.filterMap (attOf ·.2))
  unless att == "\n".intercalate (without.toList.filterMap (attOf ·.2)) do
    throwError "{path}: the AT&T lines differ"
  -- Kraken's syntax has no `.byte`: `asm_text_nasm` reads a byte with AsmRead's `byteWord`
  let kraken := withLines.toList.filter (fun (_, i) => match i with | .word 1 _ => false | _ => true)
  unless (← Kraken.X64.Parser.Meta.parse ("\n".intercalate (kraken.filterMap (attOf ·.2)))) ==
      kraken.filterMap (·.2.directive?) do
    throwError "{path}: Kraken's parser does not read the AT&T lines as the reader's program"
  unless withLines.toList.map (·.1) == without.toList.map (fun (k, _) => (kept[k - 1]!).1) do
    throwError "{path}: the line numbers are not the file's own lines"
  let dropped := (numbered text).length - kept.length
  return s!"{path}: {dropped} %line lines; with and without them {withLines.size} items, {prog.length} directives"

/--
info: tests/nasm/line/goose.asm: 14 %line lines; with and without them 34 items, 28 directives
tests/nasm/line/forms.asm: 9 %line lines; with and without them 9 items, 8 directives
tests/nasm/asmtext/line/add3.asm: 2 %line lines; with and without them 7 items, 3 directives
tests/nasm/asmtext/line/qr_step.asm: 5 %line lines; with and without them 13 items, 11 directives
tests/nasm/asmtext/line/sum4.asm: 8 %line lines; with and without them 35 items, 28 directives
-/
#guard_msgs in
run_meta do
  let mut out : Array String := #[]
  for f in lineFiles do out := out.push (← checkFile f)
  logInfo m!"{"\n".intercalate out.toList}"

end GrakenTests.Nasm.LineTest
