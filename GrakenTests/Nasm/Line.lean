module

import Graken.Nasm
import Lean.Meta.Basic
meta import Graken.Nasm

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

end GrakenTests.Nasm.LineTest
