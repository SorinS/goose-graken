module

public import Graken.Nasm.Lex
public import Graken.Nasm.Expr
public import Graken.Nasm.Operand
public import Graken.Nasm.Instr
public import Graken.Nasm.Read
public import Graken.Nasm.Map
public import Graken.Nasm.ATT

/-!
# Graken's NASM code reader

NASM-syntax x86-64 assembly to the values of Kraken's syntax (`Instr`, `Directive`, `Program`): exactly
those Kraken's AT&T parser gives for the same program written in AT&T syntax. `parseProgram` reads a text,
`readText` gives every line's items (labels, instructions, data, and the directives without bytes that
AsmRead's conventions need), with their line numbers. nasm's `%line` lines, which goose-goose is to
write so that debuggers show the Goose source, have no items, and the line numbers are the text's own.
`ATT.attLine` spells an instruction in AT&T as AsmRead's conventions write it.

`asm_text_nasm`, AsmRead's command for NASM files, is in `Graken.Nasm.AsmText` (it imports AsmRead and
Kraken's parser).
-/
