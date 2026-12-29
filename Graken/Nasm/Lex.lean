module

public import Kraken.X64.Syntax

/-!
# NASM lines: comments, tokens, numbers

The first stage of Graken's NASM reader (`Graken.Nasm`): one line of NASM text without its comment, cut
into tokens. Numbers are read as nasm 3.02 reads them:

* a prefix `0x`/`0h` (hex), `0d`/`0t` (decimal), `0o`/`0q` (octal), `0b`/`0y` (binary), on a token of more
  than two characters, or a suffix `h`/`x`, `d`/`t`, `o`/`q`, `b`/`y`, in either case; when a token has
  both, the larger radix wins (`0x1d` is hex, `0b1h` is hex `b1`, `0b1d` is an error), as nasm's
  `readnum` decides;
* `_` may stand anywhere after the first character and is skipped (`1_000`);
* a leading zero is not octal (`010` is ten);
* a value must be below `2 ^ 64` (nasm warns and wraps; the reader refuses).

`$` as a hex prefix (`$0f`, deprecated in nasm), floating-point constants and backquoted strings are
refused. `'...'` and `"..."` are character constants of at most eight characters, little-endian, as in
nasm. Identifiers are what Kraken's own parser takes as a label, `[A-Za-z_.][A-Za-z0-9_.]*`, so that every
name the reader gives has an AT&T spelling.

The reader's lines are the text between line feeds, and each must be one line to nasm as well, or nasm
would read other instructions than the reader does. So `lexLine` refuses a line that ends in `\`, which
nasm (and goose-asm) joins to the next line before removing comments, so that a comment's `\` takes the
next line into the comment; and a line with a carriage return, a NUL or a ^Z, at each of which nasm 3.02
ends a line (its `line_from_file`).

## `%line`

`%line N[+M] [file]` (nasm 3.02's manual, 5.14.1) tells nasm that this line is line `N` of `file` and
that each line after it is `M` lines further on (1 if `+M` is not written), so the next line is line
`N + M`. goose-goose writes `%line N+0 file.goose` before the instructions of Goose line `N`, which are
then all line `N`, so that the debug information nasm and goose-asm write names the Goose source and
line (nasm 3.02's DWARF line table, `-g -F dwarf`, does). nasm's preprocessor takes the directive before
anything else on its line (after joining lines and removing the comment), and it writes nothing. So
`lexLine` gives it no token, like a comment, and the reader reads the line as an empty one: no item, no
Kraken directive. `asm_text_nasm`, which calls `lexLine` as well as `readLine` on each line, takes it the
same way. Line numbers stay the file's own lines: `%line` changes only what nasm and goose-asm write in
their messages, listings and debug information.

The reader takes the directive as nasm does: after blanks, `%line` in any case, a blank, `N` in decimal
digits, optionally `+M` right after it, `M` in decimal digits, and optionally blanks and a file name,
either quoted with `'` or `"` (nasm's quotes, without escapes), or unquoted: the rest of the line, its
words joined by one blank, as nasm joins its tokens. `lineDirective?` gives the directive. Refused, with a
message, is what nasm refuses (`%line`, `%line x`, `%line 5+`, `%line5`, ...) and what nasm takes but
whose meaning would be a guess: `N` or `M` spelled otherwise than in decimal digits (`0x10`, `10h`,
`1_000`) or not below `2 ^ 31` (nasm keeps them in a 32-bit `int`), a negative increment `N-M`, an empty
or unclosed quoted name or anything after one (nasm ignores it, as it ignores gcc's flags there), an
unquoted name beginning with `+` or `-` (nasm takes `%line 5 +1` as the file `+1`) or holding a quote, a
backquote or `%` (nasm reads a string or the preprocessor there), a character outside printable ASCII,
and cpp's form `# N "file"`, which nasm also takes.
-/

@[expose] public section

namespace Graken.Nasm

/-- A token of a NASM line. -/
inductive Tok where
  /-- an identifier, as written: a mnemonic, a register, a keyword or a label -/
  | ident (s : String)
  /-- a number -/
  | num (v : Nat)
  /-- a character constant: its characters -/
  | str (s : String)
  /-- an operator or punctuation: `[ ] , : ( ) + - * / // << >> & | ^ ~ $ $$` -/
  | sym (s : String)
  deriving Repr, BEq, Inhabited, DecidableEq

def Tok.show : Tok → String
  | .ident s => s
  | .num v => toString v
  | .str s => "'" ++ s ++ "'"
  | .sym s => s

def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_' || c == '.'
def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'

/-- The radix a letter names as a prefix (after `0`) or a suffix of a number. -/
def radixLetter (c : Char) : Option Nat :=
  match c.toLower with
  | 'x' | 'h' => some 16
  | 'd' | 't' => some 10
  | 'o' | 'q' => some 8
  | 'b' | 'y' => some 2
  | _ => none

def digitValue (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'z' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

/-- The value of a number token (`[0-9][0-9A-Za-z_]*`), by nasm's rules (see the module's doc). -/
def readNum (s : List Char) : Except String Nat := do
  let tok := String.ofList s
  let pre : Option Nat := match s with
    | '0' :: c :: _ :: _ => radixLetter c
    | _ => none
  let suf : Option Nat := s.getLast?.bind radixLetter
  let (radix, digits) : Nat × List Char := match pre, suf with
    | some p, some q => if p > q then (p, s.drop 2) else (q, s.dropLast)
    | some p, none => (p, s.drop 2)
    | none, some q => (q, s.dropLast)
    | none, none => (10, s)
  let mut v := 0
  for c in digits do
    if c == '_' then continue
    match digitValue c with
    | some d =>
      if d < radix then v := v * radix + d
      else throw s!"'{tok}' is not a number (the digit '{c}' is not one of radix {radix})"
    | none => throw s!"'{tok}' is not a number"
  unless v < 2 ^ 64 do throw s!"the number {tok} does not fit 64 bits"
  return v

/-- The value of a character constant: its characters as bytes, little-endian (`'ab'` is `0x6261`). -/
def charValue (s : String) : Except String Nat := do
  let cs := s.toList
  if cs.length > 8 then throw s!"the character constant '{s}' has more than eight characters"
  if cs.any (fun c => c.toNat > 127) then throw s!"the character constant '{s}' is not ASCII"
  return cs.foldr (fun c acc => acc * 256 + c.toNat) 0

/-- The line without its comment: everything before the first `;` outside a character constant. -/
def stripComment (cs : List Char) : List Char := go cs none []
where
  go : List Char → Option Char → List Char → List Char
    | [], _, acc => acc.reverse
    | c :: rest, some q, acc => go rest (if c == q then none else some q) (c :: acc)
    | ';' :: _, none, acc => acc.reverse
    | c :: rest, none, acc => go rest (if c == '\'' || c == '"' then some c else none) (c :: acc)

/-- The operators of two characters, tried before those of one. -/
def twoCharSyms : List String := ["//", "<<", ">>", "$$"]
def oneCharSyms : List Char := ['[', ']', ',', ':', '(', ')', '+', '-', '*', '/', '&', '|', '^', '~', '$']

/-- The tokens of a line without its comment. -/
partial def tokenize (cs : List Char) : Except String (List Tok) := go cs []
where
  go (cs : List Char) (acc : List Tok) : Except String (List Tok) := do
    match cs with
    | [] => return acc.reverse
    | c :: rest =>
      if c == ' ' || c == '\t' then go rest acc
      else if c == '\'' || c == '"' then
        let body := rest.takeWhile (· != c)
        if body.length == rest.length then throw s!"the character constant {c}{String.ofList body} is not closed"
        go (rest.drop (body.length + 1)) (.str (String.ofList body) :: acc)
      else if c == '`' then throw "backquoted strings are not supported"
      else if c.isDigit then
        let t := cs.takeWhile (fun c => c.isAlphanum || c == '_')
        let after := cs.drop t.length
        if after.head? == some '.' then throw s!"floating-point constants are not supported: '{String.ofList (t ++ after.take 4)}...'"
        go after (.num (← readNum t) :: acc)
      else if c == '$' && (rest.head?.map Char.isDigit).getD false then
        throw s!"'$' as a hex prefix is deprecated in nasm and not supported: write 0x{String.ofList (rest.takeWhile Char.isAlphanum)}"
      else if c == '$' && (rest.head?.map isIdentStart).getD false && rest.head? != some '.' then
        -- `$name`: a name that would otherwise be a keyword
        let t := rest.takeWhile isIdentChar
        go (rest.drop t.length) (.ident ("$" ++ String.ofList t) :: acc)
      else if isIdentStart c then
        let t := cs.takeWhile isIdentChar
        let after := cs.drop t.length
        -- nasm's identifiers may also hold `$ # @ ~ ?`; Kraken's labels may not
        match after with
        | d :: _ =>
          if d == '?' || d == '@' || d == '#' || d == '$' || d == '~' then
            throw s!"'{String.ofList t}{d}...': Kraken's labels are [A-Za-z_.][A-Za-z0-9_.]*"
          else go after (.ident (String.ofList t) :: acc)
        | [] => go after (.ident (String.ofList t) :: acc)
      else
        let two := String.ofList (cs.take 2)
        if twoCharSyms.contains two then go (cs.drop 2) (.sym two :: acc)
        else if oneCharSyms.contains c then go rest (.sym (String.singleton c) :: acc)
        else if c == '%' then throw "'%' (the preprocessor but '%line', and nasm's % and %% operators) is not supported"
        else if c == '?' then throw "'?' is not supported (Kraken's labels are [A-Za-z_.][A-Za-z0-9_.]*)"
        else if c.toNat > 127 || c.toNat < 32 then throw "only printable ASCII is allowed"
        else throw s!"unexpected character '{c}'"

/-- A line of the text (what stands between two line feeds) that is one line to nasm as well, or why
not: nasm joins the next line to a line ending in `\`, even to a comment, and ends a line at a carriage
return, a NUL or a ^Z. -/
def checkOneLine (cs : List Char) : Except String Unit := do
  if cs.any (fun c => c == '\r' || c == '\x00' || c == '\x1a') then
    throw "a carriage return, NUL or ^Z, at which nasm ends a line (the reader's lines end at line feeds only)"
  if cs.getLast? == some '\\' then
    throw "the line ends in '\\', which joins the next line to it in nasm, even to a comment: the reader reads one line at a time"

/-- nasm's `%line N[+M] [file]`: this line is line `line` of `file`, and each line after it is `inc`
lines further on (the next line is line `line + inc`). -/
structure LineDirective where
  line : Nat
  inc : Nat := 1
  file : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

def isBlank (c : Char) : Bool := c == ' ' || c == '\t'

/-- The words of a text, as nasm's preprocessor joins its tokens back: with one blank between two. -/
def blankWords (cs : List Char) : List String :=
  let (cur, acc) := cs.foldr (init := (([] : List Char), ([] : List String))) fun c (cur, acc) =>
    if isBlank c then ([], if cur.isEmpty then acc else String.ofList cur :: acc) else (c :: cur, acc)
  if cur.isEmpty then acc else String.ofList cur :: acc

/-- A number of `%line`, in decimal digits: below `2 ^ 31`, which nasm reads as written (it keeps line
numbers in a 32-bit `int`). -/
def lineNumber (what : String) (ds : List Char) : Except String Nat := do
  let v := ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
  unless v < 2 ^ 31 do
    throw s!"the {what} {String.ofList ds} of '%line' is not below 2^31 (nasm keeps it in a 32-bit int)"
  return v

/-- The file name of a `%line`, from its first character to the end of the line. -/
def lineFile (cs : List Char) : Except String (Option String) := do
  match cs with
  | [] => return none
  | q :: body =>
    if q == '\'' || q == '"' then
      let name := body.takeWhile (· != q)
      if name.length == body.length then
        throw s!"the file name {q}{String.ofList name} of '%line' is not closed"
      unless (body.drop (name.length + 1)).all isBlank do
        throw "nothing may follow the quoted file name of '%line' (nasm ignores it, as it ignores gcc's flags there)"
      if name.isEmpty then throw "the file name of '%line' is empty"
      return some (String.ofList name)
    let name := " ".intercalate (blankWords cs)
    if q == '`' then throw "backquoted strings are not supported: quote the file name of '%line' with ' or \""
    if q == '+' || q == '-' then
      throw s!"nasm takes '{name}' as the file name of '%line': write the increment right after the line number (%line N+M), or quote a name that begins with '{q}'"
    if cs.any (fun c => c == '\'' || c == '"' || c == '`' || c == '%') then
      throw s!"the unquoted file name {name} of '%line' holds a quote, a backquote or '%', where nasm reads a string or the preprocessor: quote the name with ' or \""
    return some name

/-- The rest of a `%line` line after the word `%line`: ` N[+M] [file]`. -/
def lineArgs (cs : List Char) : Except String LineDirective := do
  let usage := "%line N[+M] [file], with N and M in decimal"
  if cs.any (fun c => !(isBlank c || (32 ≤ c.toNat && c.toNat < 127))) then
    throw "only printable ASCII in a '%line' line"
  let s := cs.dropWhile isBlank
  let n := s.takeWhile Char.isDigit
  if n.isEmpty then throw s!"'%line' takes a line number: {usage}"
  let line ← lineNumber "line number" n
  let (inc, rest) ← match s.drop n.length with
    | '+' :: t => do
      let m := t.takeWhile Char.isDigit
      if m.isEmpty then throw "'%line N+M': M is a decimal number right after '+'"
      pure ((← lineNumber "increment" m), t.drop m.length)
    | '-' :: _ => throw s!"'%line N-M', a negative increment, is not supported (nasm takes it): {usage}"
    | r => pure (1, r)
  match rest with
  | [] => return { line, inc }
  | c :: _ =>
    unless isBlank c do
      throw s!"'%line {String.ofList (s.takeWhile (!isBlank ·))}': N and M are written in decimal digits, and a blank stands before the file name"
    return { line, inc, file := ← lineFile (rest.dropWhile isBlank) }

/-- Whether a line without its comment is a `%line` directive: `none` if it does not begin with the word
`%line` (in any case, after blanks), else the directive or why the reader refuses it. -/
def lineDirective? (cs : List Char) : Option (Except String LineDirective) :=
  match cs.dropWhile isBlank with
  | '%' :: rest =>
    let w := rest.takeWhile isIdentChar
    if w.map Char.toLower == ['l', 'i', 'n', 'e'] then some (lineArgs (rest.drop w.length)) else none
  | _ => none

/-- The tokens of a line of NASM text, its comment removed; none for a `%line` directive, which nasm's
preprocessor takes before anything else on the line and which writes nothing. -/
def lexLine (line : String) : Except String (List Tok) := do
  let cs := line.toList
  checkOneLine cs
  if cs.head? == some '#' then
    throw "a line beginning with '#', which nasm reads as cpp's line directive ('# N \"file\"'): write %line N[+M] [file] (nasm's comments begin with ';')"
  let body := stripComment cs
  match lineDirective? body with
  | some d => do let _ ← d; return []
  | none => tokenize body

end Graken.Nasm
