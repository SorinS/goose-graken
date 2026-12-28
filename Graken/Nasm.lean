module

public import Graken.Nasm.Lex
public import Graken.Nasm.Expr
public import Graken.Nasm.Operand
public import Graken.Nasm.Instr
public import Graken.Nasm.Read

/-!
# Graken's NASM reader

NASM-syntax x86-64 assembly to the values of Kraken's syntax (`Instr`, `Directive`, `Program`): exactly
those Kraken's AT&T parser gives for the same program written in AT&T syntax. `parseProgram` reads a text,
`readText` gives every line's items (labels, instructions, data, and the directives without bytes that
AsmRead's conventions need), with their line numbers.
-/
