module

public import Graken.ByteCheck.Elf
public import Graken.ByteCheck.Compare
public import Graken.Nasm.Read
public import AsmRead.Sha256

/-!
# The byte check (A5): a linked executable against the proved files

`checkManifest` takes a linked x86-64 ELF file (`Graken.ByteCheck.Elf`) and a MANIFEST of NASM files, the one an
`asm_text_nasm` line pins, and confirms for each file, as the loader maps the executable:

1. **its symbol is there**: the file's code begins with a global label, and exactly one symbol of the
   executable has that name (with the prefix the assembler gave the file's global and extern names, nasm's
   and goose-asm's `--prefix`), in `.text`;
2. **its bytes are the proof's instructions**: from that symbol's address, each instruction line in turn is
   decoded by Doppio's decoder (`Doppio.Bytes.decode`) from the bytes there, in a segment that is executable and
   not writable, and must be the instruction Graken's NASM code reader (`Graken.Nasm.readText`) gives for the line
   (`Graken.ByteCheck.same`), in order, every label at the address where the decoding reaches it; a global label
   must be its symbol's address, and a local symbol of a label's name inside the file's code must be the
   label's address;
3. **every call or jump outside the file lands on its symbol**: a name the file declares `extern` is at the
   address of the executable's one symbol of that name (prefixed), and the decoded `call`, `jmp`, `jcc` or
   RIP-relative operand must reach exactly it: the relocations the linker applied, checked;
4. **its tables are there**: the file's `section .rodata` (labels, `db`/`dw`/`dd`/`dq` of one number, `align n,
   db 0`) is laid out as nasm lays it out, at the address the first instruction that uses one of its labels
   reaches; every `align` holds at that address, every use reaches its label, and the executable holds the
   table byte for byte there, in a segment that is neither writable nor executable. nasm lays out each object's
   `.rodata` from its own offset 0, and so does `asm_text_nasm` each file's table part (`NAME.rodata.<stem>`):
   the table found here is the proof's.

Anything unexpected is a failure that says why; nothing is skipped. The MANIFEST pins each file by its
SHA-256, checked here with AsmRead's SHA-256 (the one `asm_text_nasm` checks the pins with), and the
MANIFEST's own SHA-256 may be given, as the proof's `asm_text_nasm` line and goose-lean's `statements.txt` pin
it.

The reader's instruction is the proof's: `asm_text_nasm` declares, for each line, the term Kraken's parser gives
for the line's AT&T spelling and refuses the file unless that term is the reader's value; the check reads the
same pinned file with the same reader.

**Trusted, with what it uses**: this file, `Graken.ByteCheck.Compare`, `Graken.ByteCheck.Elf`, Doppio's decoder,
Graken's NASM code reader and AsmRead's SHA-256. The address of a table is found by reading the operand `[rip+d]`
off the printing of its first use's decoded instruction; that reading need not be trusted, since every use is
then compared with the reader's instruction with the table at that address.
-/

@[expose] public section

namespace Graken.ByteCheck

open Kraken.X64 Doppio.Bytes Graken.Nasm Elf

/-- What the check prints, and how many failures it found. -/
structure Report where
  out : Array String := #[]
  failures : Nat := 0

def Report.note (r : Report) (s : String) : Report := { r with out := r.out.push s }
def Report.fail (r : Report) (s : String) : Report := { r with out := r.out.push s!"FAIL {s}", failures := r.failures + 1 }
def Report.append (r s : Report) : Report := { out := r.out ++ s.out, failures := r.failures + s.failures }

/-- Bytes in hexadecimal, separated by blanks. -/
def hexBytes (bs : List Nat) : String :=
  " ".intercalate (bs.map fun b => String.ofList [Nat.digitChar (b / 16), Nat.digitChar (b % 16)])

/-- `i` names the label `l` (renaming `l` changes it). -/
def mentions (i : Instr) (l : String) : Bool :=
  mapInstr (ConstMap.rename fun x => if x == l then x ++ "'" else x) i != i

/-- `i` still names a label (renaming every label changes it). -/
def namesLabel (i : Instr) : Bool := mapInstr (ConstMap.rename (· ++ "'")) i != i

/-- The `d` of the operand `[rip+d]` in Kraken's printing of a decoded instruction, if it has one. -/
def ripDisp? (i : Instr) : Option Int :=
  match (showI i).splitOn "[rip+" with
  | [_, rest] =>
    let s := String.ofList (rest.toList.takeWhile fun c => c == '-' || c.isDigit)
    s.toInt?
  | _ => none

/-- The MANIFEST's files: `<sha256>  <name>.asm` on each line, a plain name, as `asm_text_nasm` reads it. -/
def parseManifest (text : String) : Except String (Array (String × String)) := do
  let mut out := #[]
  for l in text.splitOn "\n" do
    if l.isEmpty then continue
    match l.splitOn "  " with
    | [h, n] =>
      unless h.length == 64 && h.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do throw s!"bad sha256 '{h}'"
      let stem := (n.dropEnd 4).toString
      unless n.endsWith ".asm" && !stem.isEmpty && (stem.toList.head!.isAlpha || stem.toList.head! == '_') &&
          stem.all (fun c => c.isAlphanum || c == '_') do
        throw s!"bad file name '{n}' (a plain name <function>.asm in the MANIFEST's directory)"
      out := out.push (n, h)
    | _ => throw s!"bad line '{l}' (want '<sha256>  <name>')"
  if out.isEmpty then throw "no file"
  return out

/-- One instruction line, as decoded: its line, the reader's instruction, the decoder's, its address, its bytes. -/
structure Row where
  line : Nat
  instr : Instr
  decoded : Decoded
  at_ : Nat
  bytes : List Nat

/-- **Check one file** (its path for messages, its text) against the executable `f`, its global and extern names
prefixed with `pfx`. -/
def checkFile (f : File) (path text pfx : String) (verbose : Bool) : Report := Id.run do
  let mut r : Report := {}
  let src := (text.splitOn "\n").toArray
  let lineText (n : Nat) : String :=
    " ".intercalate (((((src[n - 1]?.getD "").splitOn ";").head!).split (fun c => c == ' ' || c == '\t')).toList.map
      (·.toString) |>.filter (!·.isEmpty))
  let at_ (n : Nat) : String := s!"{path}:{n}"
  if let .error e := readText text then return r.fail s!"{path}: Graken's NASM code reader refuses it: {e}"
  let items := (readText text).toOption.getD #[]
  -- the parts of the file, in AsmRead's conventions as asm_text_nasm reads them
  let mut phase := 0
  let mut code : Array (Nat × Item) := #[]
  let mut ro : Array (Nat × Item) := #[]
  let mut globals : Std.HashSet String := {}
  let mut externs : Array (Nat × String) := #[]
  for (n, it) in items do
    match it with
    | .bits _ | .default _ =>
      unless phase == 0 do return r.fail s!"{at_ n}: 'bits' and 'default' come before 'section .text'"
    | .section s =>
      if s == ".text" && phase == 0 then phase := 1
      else if s == ".rodata" && phase == 1 then phase := 2
      else return r.fail s!"{at_ n}: 'section {s}': a file has 'section .text', then optionally 'section .rodata'"
    | .global name _ => globals := globals.insert name
    | .static _ _ => pure ()
    | .extern name => externs := externs.push (n, name)
    | .label _ =>
      if phase == 1 then code := code.push (n, it)
      else if phase == 2 then ro := ro.push (n, it)
      else return r.fail s!"{at_ n}: a label before 'section .text'"
    | .instr _ =>
      unless phase == 1 do return r.fail s!"{at_ n}: an instruction outside 'section .text'"
      code := code.push (n, it)
    | .word _ _ =>
      unless phase == 2 do return r.fail s!"{at_ n}: data outside 'section .rodata'"
      ro := ro.push (n, it)
    | .align _ fill =>
      unless phase == 2 && fill == 0 do return r.fail s!"{at_ n}: 'align' only in 'section .rodata', as 'align n, db 0'"
      ro := ro.push (n, it)
  -- 1. the symbol of the file's first label
  let some (n0, Item.label l0) := code[0]? | return r.fail s!"{path}: the code does not begin with a label"
  unless globals.contains l0 do
    return r.fail s!"{at_ n0}: the code begins with {l0}, which is not global: where the file is in the executable is not known"
  if let .error e := f.symbol (pfx ++ l0) then return r.fail s!"{at_ n0}: {l0}: {e}"
  let some sym := (f.symbol (pfx ++ l0)).toOption | return r
  let sec := f.sections[sym.shndx]!
  unless sec.name == ".text" && (sym.type == STT_NOTYPE || sym.type == STT_FUNC) do
    return r.fail s!"{at_ n0}: the symbol {pfx ++ l0} is {if sym.type == STT_NOTYPE || sym.type == STT_FUNC then "" else s!"of type {sym.type}, not a function or a plain label, and "}in {sec.name}, not .text"
  let secEnd := sec.addr + sec.size
  -- 2. pass 1: decode from the symbol's address, instruction line after instruction line
  let mut cur := sym.value
  let mut addr : Std.HashMap String Int := {}
  let mut labelAt : Array (Nat × String × Nat) := #[]
  let mut rows : Array Row := #[]
  for (n, it) in code do
    match it with
    | .label l =>
      addr := addr.insert l cur
      labelAt := labelAt.push (n, l, cur)
    | .instr i =>
      unless cur < secEnd do return r.fail s!"{at_ n}: {lineText n}: the code runs past the end of .text at {hex secEnd}"
      match f.load cur (min 15 (secEnd - cur)) true ".text" with
      | .error e => return r.fail s!"{at_ n}: {lineText n}: {e}"
      | .ok w =>
        let ws := w.toList.map (·.toNat)
        match decode ws with
        | none =>
          return r.fail s!"{at_ n}: {lineText n}: the bytes at {hex cur} ({hexBytes (ws.take 8)} ...) are no instruction the decoder reads"
        | some (d, len) =>
          rows := rows.push { line := n, instr := i, decoded := d, at_ := cur, bytes := ws.take len }
          cur := cur + len
    | _ => pure ()
  let codeEnd := cur
  -- labels: a global one is its symbol; a local symbol of a label's name inside the code is the label
  for (n, l, a) in labelAt do
    if globals.contains l then
      match f.symbol (pfx ++ l) with
      | .ok s => unless s.value == a do r := r.fail s!"{at_ n}: {l}: the symbol {pfx ++ l} is at {hex s.value}, the code reaches the label at {hex a}"
      | .error e => r := r.fail s!"{at_ n}: {l}: {e}"
    for s in f.symbols do
      if s.name == l && s.value != a && sym.value ≤ s.value && s.value < codeEnd && s.shndx == sym.shndx then
        r := r.fail s!"{at_ n}: {l}: a symbol {l} of the executable is at {hex s.value}, inside the file's code, which reaches the label at {hex a}"
  -- 3. the names outside the file: their symbols
  let mut outside : Array (String × String × Nat) := #[]
  for (n, e) in externs do
    if addr.contains e then r := r.fail s!"{at_ n}: {e} is declared extern and defined in the file"
    else match f.symbol (pfx ++ e) with
      | .ok s =>
        addr := addr.insert e s.value
        outside := outside.push (e, pfx ++ e, s.value)
      | .error err => r := r.fail s!"{at_ n}: extern {e}: {err}"
  -- 4. the tables: nasm's layout of the file's .rodata from offset 0, placed where its first use reaches
  let mut roBytes := 0
  let mut roStart := 0
  if !ro.isEmpty then
    let mut off := 0
    let mut maxAlign := 1
    let mut labOff : Std.HashMap String Nat := {}
    let mut want : Array (Nat × Nat × List Nat) := #[]  -- line, offset, bytes
    for (n, it) in ro do
      match it with
      | .label l => labOff := labOff.insert l off
      | .word k c =>
        let .int64 v := c | return r.fail s!"{at_ n}: {lineText n}: a data word holds one number here"
        want := want.push (n, off, leBytes k v.toInt)
        off := off + k
      | .align a _ =>
        let pad := (a - off % a) % a
        if pad > 0 then want := want.push (n, off, List.replicate pad 0)
        off := off + pad
        maxAlign := max maxAlign a
      | _ => pure ()
    let total := off
    -- where the first use of a table label reaches
    let use := rows.findSome? fun row => (labOff.toList.find? fun (l, _) => mentions row.instr l).map (row, ·)
    let mut start? : Option (Nat × Int) := none
    match use with
    | some (row, l, o) =>
      match (match row.decoded with | .instr j => ripDisp? j | _ => none) with
      | some d => start? := some (row.line, row.at_ + row.bytes.length + d - o)
      | none =>
        r := r.fail s!"{at_ row.line}: {lineText row.line}: it uses the table label {l}, but its bytes ({hexBytes row.bytes}) have no RIP-relative operand"
    | none =>
      let n := (ro.find? fun (_, it) => match it with | .label _ => true | _ => false).map (·.1) |>.getD ((ro[0]?.map (·.1)).getD 0)
      r := r.fail s!"{at_ n}: no instruction of the file uses its table: where it is in the executable is not known"
    if let some (n, s) := start? then
      if s < 0 then r := r.fail s!"{at_ n}: {lineText n}: the table would begin below address 0"
      else
        let s := s.toNat
        if s % maxAlign != 0 then
          r := r.fail s!"{at_ n}: the table, whose first use reaches it at {hex s}, has 'align {maxAlign}', which does not hold there"
        for (l, o) in labOff.toList do addr := addr.insert l (s + o)
        if total > 0 then
          match f.load s total false ".rodata" with
          | .error e => r := r.fail s!"{at_ n}: the table at {hex s}: {e}"
          | .ok b =>
            roBytes := total
            roStart := s
            for (wn, o, bs) in want do
              let got := (b.extract o (o + bs.length)).toList.map (·.toNat)
              if got == bs then
                if verbose then r := r.note s!"  {at_ wn}: {lineText wn} at {hex (s + o)} [{hexBytes got}] (data)"
              else
                r := r.fail s!"{at_ wn}: {lineText wn}: the executable holds {hexBytes got} at {hex (s + o)}, the file says {hexBytes bs} (the table is where line {n}'s use reaches)"
        for (l, o) in labOff.toList do
          let a := s + o
          if globals.contains l then
            match f.symbol (pfx ++ l) with
            | .ok sy => unless sy.value == a do r := r.fail s!"{path}: {l}: the symbol {pfx ++ l} is at {hex sy.value}, the table puts the label at {hex a}"
            | .error e => r := r.fail s!"{path}: {l}: {e}"
          for sy in f.symbols do
            if sy.name == l && sy.value != a && s ≤ sy.value && sy.value < s + total then
              r := r.fail s!"{path}: {l}: a symbol {l} of the executable is at {hex sy.value}, inside the table, which puts the label at {hex a}"
  -- pass 2: each instruction, its labels at their addresses
  for row in rows do
    let next : Int := row.at_ + row.bytes.length
    let shown := s!"{at_ row.line}: {lineText row.line} at {hex row.at_} [{hexBytes row.bytes}]"
    if same addr next row.decoded row.instr then
      if verbose then r := r.note s!"  {shown}: {showD row.decoded}"
    else
      let resolved := resolve addr next row.instr
      let mut why := s!"the bytes are {showD row.decoded}; the proof's instruction, its labels at their addresses, is {showI resolved}"
      if namesLabel resolved then why := why ++ " (it names a label that has no address: neither defined in the file nor declared extern)"
      -- a call or jump: where it lands
      let target? : Option (String × Int) := match row.instr, row.decoded with
        | .regular _ _ (.call (.rel (.sub (.label l) .after_current_instruction))), .instr (.regular _ _ (.call (.rel (.int64 v)))) => some (l, v.toInt)
        | .regular _ _ (.jmp (.rel (.sub (.label l) .after_current_instruction))), .instr (.regular _ _ (.jmp (.rel (.int64 v)))) => some (l, v.toInt)
        | .regular _ _ (.jcc _ l), .jcc _ rel => some (l, rel.toInt)
        | _, _ => none
      if let some (l, v) := target? then
        let lands := (next + v) % (2 ^ 64 : Int)
        let names := f.namesAt lands.toNat
        let there := if names.isEmpty then "" else s!" ({", ".intercalate names})"
        let wanted := match addr[l]? with
          | some a => s!"{if globals.contains l || outside.any (·.1 == l) then pfx ++ l else l} at {hex a.toNat}"
          | none => s!"{l}, which has no address"
        why := s!"it lands on {hex lands.toNat}{there}, not on {wanted}"
      r := r.fail s!"{shown}: {why}"
  if r.failures == 0 then
    let roNote := if roBytes > 0 then s!", and its table, {roBytes} bytes at {hex roStart}" else ""
    r := r.note s!"{path}: {l0} at {hex sym.value} ({pfx ++ l0}): {rows.size} instructions, {codeEnd - sym.value} bytes{roNote}, the proof's"
    for (e, en, a) in outside do
      r := r.note s!"  extern {e}: {en} at {hex a}"
  return r

/-- **Check every file of a MANIFEST** (read from `mpath`; its files from its directory) against `f`, the
MANIFEST's SHA-256 against `pin` if one is given. -/
def checkManifest (f : File) (mpath pfx : String) (pin : Option String) (verbose : Bool) : IO Report := do
  let mut r : Report := {}
  let mbytes ← IO.FS.readBinFile mpath
  let msha := AsmRead.Sha256.hex mbytes
  if let some p := pin then
    unless p == msha do return r.fail s!"{mpath}: its sha256 is {msha}, the pin says {p}"
  let some mtext := String.fromUTF8? mbytes | return r.fail s!"{mpath}: not UTF-8"
  let files ← match parseManifest mtext with
    | .ok fs => pure fs
    | .error e => return r.fail s!"{mpath}: {e}"
  r := r.note s!"{mpath}: sha256 {msha}{if pin.isSome then " (pinned)" else " (no pin given)"}, {files.size} {if files.size == 1 then "file" else "files"}{if pfx.isEmpty then "" else s!", their global and extern names prefixed {pfx}"}"
  let dir := (System.FilePath.mk mpath).parent.getD "."
  for (name, sha) in files do
    let p := dir / name
    let bytes ← IO.FS.readBinFile p
    let h := AsmRead.Sha256.hex bytes
    unless h == sha do
      r := r.fail s!"{p}: its sha256 is {h}, the MANIFEST says {sha}"
      continue
    let some text := String.fromUTF8? bytes | r := r.fail s!"{p}: not UTF-8"; continue
    r := r.append (checkFile f p.toString text pfx verbose)
  return r

end Graken.ByteCheck
