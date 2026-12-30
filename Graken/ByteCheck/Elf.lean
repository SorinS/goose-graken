module

/-!
# A minimal reader of ELF64 files, for the byte check

The byte check (`Graken.ByteCheck.Check`) reads a linked x86-64 executable as the loader does: the bytes at an
address are the bytes of the file that the one `PT_LOAD` segment holding that address maps there. This reader
takes from the file only what the check needs, and refuses anything else it would have to guess about:

* the header: ELF64, little-endian, version 1, the System V or GNU/Linux ABI, x86-64, an executable (`ET_EXEC`)
  or a position-independent executable or shared object (`ET_DYN`);
* the section headers, with their names from the section-name table: which section an address is in, its kind
  and its flags;
* the symbol table (`.symtab`, `SHT_SYMTAB`) and its string table: the address of each name;
* the program headers: the `PT_LOAD` segments, which say which bytes of the file are at which address and
  whether that memory is executable or writable, and `PT_DYNAMIC`, read only to refuse a file whose dynamic
  section lets the loader patch read-only segments (`DT_TEXTREL`, or `DF_TEXTREL` in `DT_FLAGS`).

**This file is trusted.** It is written from the System V ABI's ELF chapter (gABI, "Object Files" and "Program
Loading") and its x86-64 supplement. What it gives for a file depends on the file's bytes alone.

Without `TEXTREL`, the dynamic linker writes nothing into a segment that is not writable (a relocation there
would fault, not patch), so the bytes of a non-writable segment are, once loaded, the bytes of the file: that
is why `load` requires the segment of every byte it reads to be not writable. The symbol table is not read by
the loader at all; the check takes it only to find where a name is, and then reads the bytes there through the
segments.
-/

@[expose] public section

namespace Graken.ByteCheck.Elf

/-- `0x` and the hexadecimal digits of `n`. -/
def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The `n` bytes at `off`, little-endian, or an error if the file ends before them. -/
def le (b : ByteArray) (off n : Nat) : Except String Nat := do
  unless off + n ≤ b.size do throw s!"the file ends at byte {b.size}, before the field at {off} of {n} bytes"
  return (List.range n).foldr (fun j acc => acc * 256 + (b.get! (off + j)).toNat) 0

/-- The NUL-terminated string at `start`, which must end before `limit` (a string table's end). -/
def cstring (b : ByteArray) (start limit : Nat) : Except String String := do
  unless limit ≤ b.size do throw "a string table runs past the end of the file"
  let mut i := start
  while i < limit && b.get! i != 0 do i := i + 1
  unless i < limit do throw s!"a name at {start} is not NUL-terminated inside its string table"
  match String.fromUTF8? (b.extract start i) with
  | some s => return s
  | none => throw s!"a name at {start} is not UTF-8"

/-- Section types (`sh_type`). -/
def SHT_PROGBITS := 1
def SHT_SYMTAB := 2
def SHT_STRTAB := 3
def SHT_NOBITS := 8
/-- Section flags (`sh_flags`). -/
def SHF_WRITE := 1
def SHF_ALLOC := 2
def SHF_EXECINSTR := 4
/-- Segment types (`p_type`) and flags (`p_flags`). -/
def PT_LOAD := 1
def PT_DYNAMIC := 2
def PF_X := 1
def PF_W := 2
def PF_R := 4
/-- Special section indices (`st_shndx`). -/
def SHN_UNDEF := 0
def SHN_LORESERVE := 0xff00
/-- Symbol types (`st_info & 0xf`). -/
def STT_NOTYPE := 0
def STT_OBJECT := 1
def STT_FUNC := 2

/-- Whether bit `f` is set in the flags `x`. -/
def has (x f : Nat) : Bool := x / f % 2 == 1

structure Section where
  index : Nat
  name : String
  type : Nat
  flags : Nat
  addr : Nat
  offset : Nat
  size : Nat
  link : Nat
  entsize : Nat
  deriving Inhabited

structure Segment where
  type : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  filesz : Nat
  memsz : Nat
  deriving Inhabited

structure Symbol where
  name : String
  /-- `st_info >> 4`: local 0, global 1, weak 2. -/
  bind : Nat
  /-- `st_info & 0xf`. -/
  type : Nat
  shndx : Nat
  value : Nat
  size : Nat
  deriving Inhabited

/-- What the check knows of a file. -/
structure File where
  bytes : ByteArray
  /-- `e_type`: 2 (`ET_EXEC`) or 3 (`ET_DYN`). -/
  type : Nat
  sections : Array Section
  /-- The `PT_LOAD` segments. -/
  loads : Array Segment
  /-- `.symtab`'s symbols, but its first (the null symbol). -/
  symbols : Array Symbol

/-- **Read the file.** -/
def parse (b : ByteArray) : Except String File := do
  unless b.size ≥ 64 do throw "the file is shorter than an ELF header"
  unless b.get! 0 == 0x7f && b.get! 1 == 0x45 && b.get! 2 == 0x4c && b.get! 3 == 0x46 do throw "not an ELF file"
  unless b.get! 4 == 2 do throw "not ELF64 (EI_CLASS)"
  unless b.get! 5 == 1 do throw "not little-endian (EI_DATA)"
  unless b.get! 6 == 1 do throw "not ELF version 1 (EI_VERSION)"
  unless b.get! 7 == 0 || b.get! 7 == 3 do throw s!"EI_OSABI {b.get! 7}: neither System V (0) nor GNU/Linux (3)"
  let type ← le b 16 2
  unless type == 2 || type == 3 do
    throw s!"e_type {type}: neither an executable (ET_EXEC) nor a position-independent executable or shared object (ET_DYN)"
  unless (← le b 18 2) == 62 do throw "e_machine: not x86-64"
  unless (← le b 20 4) == 1 do throw "e_version: not 1"
  let phoff ← le b 32 8
  let shoff ← le b 40 8
  unless (← le b 52 2) == 64 do throw "e_ehsize: not 64"
  let phentsize ← le b 54 2
  let phnum ← le b 56 2
  let shentsize ← le b 58 2
  let shnum ← le b 60 2
  let shstrndx ← le b 62 2
  unless phnum ≥ 1 && phnum < 0xffff && phentsize == 56 do
    throw s!"the program headers: {phnum} of {phentsize} bytes (want at least one, of 56 bytes)"
  unless shnum ≥ 1 && shnum < SHN_LORESERVE && shentsize == 64 do
    throw s!"the section headers: {shnum} of {shentsize} bytes (want 1 to {SHN_LORESERVE - 1}, of 64 bytes; no extended numbering)"
  unless shstrndx < shnum do throw s!"e_shstrndx {shstrndx}: no such section"
  -- the section headers
  let mut raw : Array (Nat × Section) := #[]
  for i in [0:shnum] do
    let h := shoff + 64 * i
    let s : Section := {
      index := i, name := "", type := ← le b (h + 4) 4, flags := ← le b (h + 8) 8, addr := ← le b (h + 16) 8,
      offset := ← le b (h + 24) 8, size := ← le b (h + 32) 8, link := ← le b (h + 40) 4,
      entsize := ← le b (h + 56) 8 }
    if s.type != SHT_NOBITS && s.offset + s.size > b.size then
      throw s!"section {i} runs past the end of the file"
    raw := raw.push (← le b h 4, s)
  let shstr := raw[shstrndx]!.2
  unless shstr.type == SHT_STRTAB do throw "e_shstrndx: not a string table"
  let sections ← raw.mapM fun (n, s) => do
    unless n < shstr.size do throw s!"section {s.index}: its name is outside the section-name table"
    return { s with name := ← cstring b (shstr.offset + n) (shstr.offset + shstr.size) }
  -- the program headers
  let mut loads : Array Segment := #[]
  let mut dynamic : Option Segment := none
  for i in [0:phnum] do
    let h := phoff + 56 * i
    let p : Segment := {
      type := ← le b h 4, flags := ← le b (h + 4) 4, offset := ← le b (h + 8) 8, vaddr := ← le b (h + 16) 8,
      filesz := ← le b (h + 32) 8, memsz := ← le b (h + 40) 8 }
    if p.type == PT_LOAD || p.type == PT_DYNAMIC then
      unless p.offset + p.filesz ≤ b.size && p.filesz ≤ p.memsz do
        throw s!"program header {i}: its bytes run past the end of the file, or it holds more than it maps"
    if p.type == PT_LOAD then loads := loads.push p
    if p.type == PT_DYNAMIC then
      if dynamic.isSome then throw "two PT_DYNAMIC segments"
      dynamic := some p
  -- the dynamic section, for TEXTREL only: entries of 16 bytes, (d_tag, d_val), up to DT_NULL
  if let some d := dynamic then
    let mut k := 0
    while 16 * k + 16 ≤ d.filesz do
      let tag ← le b (d.offset + 16 * k) 8
      let val ← le b (d.offset + 16 * k + 8) 8
      if tag == 0 then break
      if tag == 22 then throw "the dynamic section has DT_TEXTREL: the loader may patch read-only segments"
      if tag == 30 && has val 4 then
        throw "the dynamic section's DT_FLAGS has DF_TEXTREL: the loader may patch read-only segments"
      k := k + 1
  -- the symbol table
  let symtabs := sections.filter (·.type == SHT_SYMTAB)
  unless symtabs.size == 1 do
    throw s!"{symtabs.size} symbol tables (SHT_SYMTAB), not one: {if symtabs.isEmpty then "a stripped file names no function" else "which is the file's?"}"
  let st := symtabs[0]!
  unless st.entsize == 24 && st.size % 24 == 0 do throw ".symtab: not of 24-byte entries"
  unless st.link < sections.size && sections[st.link]!.type == SHT_STRTAB do throw ".symtab: its string table is not one"
  let str := sections[st.link]!
  let mut symbols : Array Symbol := #[]
  for k in [1:st.size / 24] do
    let e := st.offset + 24 * k
    let n ← le b e 4
    unless n < str.size do throw s!".symtab: symbol {k}'s name is outside its string table"
    let info := b.get! (e + 4) |>.toNat
    let shndx ← le b (e + 6) 2
    if shndx == 0xffff then throw s!".symtab: symbol {k} has an extended section index (SHN_XINDEX), which this reader does not read"
    symbols := symbols.push {
      name := ← cstring b (str.offset + n) (str.offset + str.size), bind := info / 16, type := info % 16,
      shndx, value := ← le b (e + 8) 8, size := ← le b (e + 16) 8 }
  return { bytes := b, type, sections, loads, symbols }

/-- The defined symbol named `name`: there must be exactly one (of any binding) in `.symtab`. -/
def File.symbol (f : File) (name : String) : Except String Symbol := do
  let found := f.symbols.filter fun s => s.name == name && s.shndx != SHN_UNDEF
  match found.toList with
  | [s] =>
    unless s.shndx < SHN_LORESERVE && s.shndx < f.sections.size do
      throw s!"the symbol {name} is not in a section of the file (absolute, common or special: st_shndx {hex s.shndx})"
    return s
  | [] =>
    if f.symbols.any (·.name == name) then
      throw s!"the symbol {name} is not defined in the file (only referred to: a shared library's?)"
    throw s!"no symbol {name} in the file"
  | _ => throw s!"{found.size} symbols named {name} in the file: which is meant is a guess"

/-- The names of the defined symbols at `addr`, for messages. -/
def File.namesAt (f : File) (addr : Nat) : List String :=
  (f.symbols.filter fun s => s.value == addr && s.shndx != SHN_UNDEF && s.shndx < SHN_LORESERVE && !s.name.isEmpty
    && (s.type == STT_NOTYPE || s.type == STT_FUNC || s.type == STT_OBJECT)).toList.map (·.name)

/-- **The `n` bytes at the address `addr`, as the loader maps them**: from the one `PT_LOAD` segment that maps
all of them from the file (no other `PT_LOAD` maps any of them), which must be readable and not writable, and
executable if `code` (data may share a segment with code, as `.rodata` does under linkers that do not keep code
apart); and in a section named `secName`, of type `SHT_PROGBITS`, allocated, not writable, executable if `code`
and else not, that holds the same bytes of the file at the same addresses: the section headers and the program
headers agree. -/
def File.load (f : File) (addr n : Nat) (code : Bool) (secName : String) : Except String ByteArray := do
  unless n ≥ 1 do throw "nothing to read"
  let span := s!"{hex addr}..{hex (addr + n)}"
  let maps := f.loads.filter fun p => p.vaddr < addr + n && addr < p.vaddr + p.memsz
  let p ← match maps.toList with
    | [p] => pure p
    | [] => throw s!"no PT_LOAD segment maps {span}"
    | _ => throw s!"{maps.size} PT_LOAD segments map bytes of {span}"
  unless p.vaddr ≤ addr && addr + n ≤ p.vaddr + p.filesz do
    throw s!"the PT_LOAD segment at {hex p.vaddr} does not map all of {span} from the file"
  unless has p.flags PF_R && !has p.flags PF_W && (has p.flags PF_X || !code) do
    throw s!"the PT_LOAD segment at {hex p.vaddr} that maps {span} is {if has p.flags PF_R then "" else "not readable, "}{if has p.flags PF_W then "writable, " else ""}{if has p.flags PF_X then "executable" else "not executable"}: want readable, not writable{if code then ", executable" else ""}"
  let off := p.offset + (addr - p.vaddr)
  let secs := f.sections.filter fun s =>
    s.type != SHT_NOBITS && has s.flags SHF_ALLOC && s.addr < addr + n && addr < s.addr + s.size
  let s ← match secs.toList with
    | [s] => pure s
    | [] => throw s!"no section holds {span}"
    | _ => throw s!"{secs.size} sections hold bytes of {span}"
  unless s.name == secName && s.type == SHT_PROGBITS && s.addr ≤ addr && addr + n ≤ s.addr + s.size do
    throw s!"{span} is in the section {s.name}, not all in {secName}"
  unless !has s.flags SHF_WRITE && has s.flags SHF_EXECINSTR == code do
    throw s!"the section {s.name} is {if has s.flags SHF_WRITE then "writable" else if code then "not executable" else "executable"}"
  unless s.offset + (addr - s.addr) == off do
    throw s!"the section {s.name} and the PT_LOAD segment at {hex p.vaddr} put different bytes of the file at {hex addr}"
  return f.bytes.extract off (off + n)

end Graken.ByteCheck.Elf
