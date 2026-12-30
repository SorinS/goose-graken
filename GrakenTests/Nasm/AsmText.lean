module

import AsmRead
import Graken.Nasm.AsmText
import Kraken.X64.Parser
meta import Kraken.X64.Parser

/-!
# `asm_text_nasm` against `asm_text`

`tests/nasm/asmtext/twins` holds three files twice, in AT&T syntax (`add3.s`, `qr_step.s`, `sum4.s`; the
first two are goose-lean's) and in NASM syntax (`.asm`): `asm_text` reads one set, `asm_text_nasm` the
other, and the programs, tables, labels and function ranges they declare must be the same terms. (sum4 is
the one file with a table part: `asm_text` lays out the tables of a set with one offset across its files,
`asm_text_nasm` each file's from its own origin, as nasm lays out each object's, which `GrakenTests/Tables.lean`
tests; on a set with one table part the two are the same.) Then a NASM local label, and refusals: where the
AT&T twin is refused, so is the NASM one. Last, the NASM twins with `%line` lines among their lines: the same
terms, with the files' own line numbers.
-/

open Lean Meta Elab Kraken.X64

namespace GrakenTests.Nasm.AsmTextTest

asm_text att from "../../tests/nasm/asmtext/twins/MANIFEST-att" sha256 "23c719918dc5a05580e64c903a7532154e9fe07d1c6029284f22224ad85d82fc" allowed "../../tools/asmread/allowed-instructions.tsv"

asm_text_nasm nasm from "../../tests/nasm/asmtext/twins/MANIFEST-nasm" sha256 "ee02919819a30bf01d727012c1fcf979a22d3f1ecd2fc63edcbc181137668544" allowed "../../tools/asmread/allowed-instructions.tsv"

/-- The constants both commands declared, which must be the same terms. (`code` joins each set's own
`fn.<stem>` constants, and `asm_text_nasm`'s `rodata` its files' table parts, `rodata.<stem>`, so they are
compared by `rfl` below. sum4 is the one file with a table part, so `rodata.sum4` must be the term of
`asm_text`'s `rodata`.) -/
def sameConsts : List Name := [`fn.add3, `fn.qr_step, `fn.sum4, `labels, `rodataLabels, `fns]

/--
info: asm_text_nasm declares the same 6 constants as asm_text, and sum4's table part is asm_text's rodata
-/
#guard_msgs in
run_meta do
  let ns := `GrakenTests.Nasm.AsmTextTest
  for (c, c') in sameConsts.map (fun c => (c, c)) ++ [(`rodata, `rodata.sum4)] do
    let a := (← getConstInfo (ns ++ `att ++ c)).value!
    let b := (← getConstInfo (ns ++ `nasm ++ c')).value!
    unless a == b do
      throwError "{c} differs between asm_text and asm_text_nasm"
  logInfo m!"asm_text_nasm declares the same {sameConsts.length} constants as asm_text, and sum4's table part is asm_text's rodata"

example : nasm.fn.add3 = att.fn.add3 := rfl
example : nasm.fn.qr_step = att.fn.qr_step := rfl
example : nasm.code = att.code := rfl
example : nasm.rodata = att.rodata := rfl
example : nasm.rodata.add3 = [] ∧ nasm.rodata.qr_step = [] := ⟨rfl, rfl⟩
example : nasm.rodata = nasm.rodata.add3 ++ (nasm.rodata.qr_step ++ nasm.rodata.sum4) := rfl

-- The positions are the NASM file's.
#guard nasm.lines.take 2 == [("add3.asm", 6), ("add3.asm", 7)]
#guard nasm.files.map (·.1) == ["add3.asm", "qr_step.asm", "sum4.asm"]

/-! A NASM local label is `<function>.<name>`. -/

asm_text_nasm loc from "../../tests/nasm/asmtext/local/MANIFEST" sha256 "89e46db079e3e49fa23b6eb4ba2477e134b618e282f13563cbba89586a23eb24" allowed "../../tools/asmread/allowed-instructions.tsv"

/--
info: loc.fn.count is Kraken's reading of its AT&T twin, with the label count.loop
-/
#guard_msgs in
run_elab do
  let e ← Kraken.X64.Parser.elabX64
    "count:\n xorl %eax, %eax\ncount.loop:\n addl $1, %eax\n cmpl %edi, %eax\n jne count.loop\n retq"
  let e ← instantiateMVars e
  unless (← getConstInfo `GrakenTests.Nasm.AsmTextTest.loc.fn.count).value! == e do
    throwError "loc.fn.count is not Kraken's reading of its AT&T twin"
  logInfo m!"loc.fn.count is Kraken's reading of its AT&T twin, with the label count.loop"

#guard loc.labels == [("count", 0), ("count.loop", 2)]

/-! `asm_text_nasm_open`: calls and jumps to a function outside the set, as `asm_text_open`. -/

asm_text_open o_att from "../../tests/nasm/asmtext/open/MANIFEST-att" sha256 "38314e2e83d47929b06d55d3bdd16069cae816fbbc56fdc6d627d9e09445d960" allowed "../../tools/asmread/allowed-instructions.tsv" outside ["ext"]

asm_text_nasm_open o_nasm from "../../tests/nasm/asmtext/open/MANIFEST-nasm" sha256 "6d6e6e057aaabd183064922d48e920d0deaeacd70128801a921f02c7a7133d2a" allowed "../../tools/asmread/allowed-instructions.tsv" outside ["ext"]

example : o_nasm.code = o_att.code := rfl
#guard o_nasm.outside == ["ext"] && o_att.outside == ["ext"]

/--
info: asm_text_nasm_open declares the same terms as asm_text_open
-/
#guard_msgs in
run_meta do
  let ns := `GrakenTests.Nasm.AsmTextTest
  for c in [`fn.caller, `outside] do
    unless (← getConstInfo (ns ++ `o_att ++ c)).value! == (← getConstInfo (ns ++ `o_nasm ++ c)).value! do
      throwError "{c} differs between asm_text_open and asm_text_nasm_open"
  logInfo "asm_text_nasm_open declares the same terms as asm_text_open"

/-! Refusals: each NASM file is refused where its AT&T twin is. -/

/--
error: asm_text: rcl.s:3: the form of 'rclq $1, %rax' is not allowed: [rclq	imm,r64]
-/
#guard_msgs in
asm_text bad_rcl from "../../tests/nasm/asmtext/bad/MANIFEST-rcl-att" sha256 "e3e9a340303292d8dc53c4721935a3be010745d8be2050139a24958ea87f49ae" allowed "../../tools/asmread/allowed-instructions.tsv"
/--
error: asm_text_nasm: rcl.asm:3: 'rcl rax, 1' (in AT&T: 'rclq $1, %rax'): the form is not allowed: [rclq	imm,r64]
-/
#guard_msgs in
asm_text_nasm bad_rcl' from "../../tests/nasm/asmtext/bad/MANIFEST-rcl-nasm" sha256 "bca6d4e40712a6ffaf36ee9d63c42f933bc2609a81a2a46febfae04485e36498" allowed "../../tools/asmread/allowed-instructions.tsv"
/--
error: asm_text: nop.s:3: the form of 'nopl (%rax)' is not allowed: [nopl	m8, nopl	m16, nopl	m32]
-/
#guard_msgs in
asm_text bad_nop from "../../tests/nasm/asmtext/bad/MANIFEST-nop-att" sha256 "9cdd0bf7c195ee3287a2006d9108803ccd7a4261641f18b8203a68110737895c" allowed "../../tools/asmread/allowed-instructions.tsv"
/--
error: asm_text_nasm: nop.asm:3: only a plain 'nop' is allowed (AsmRead refuses the multi-byte nop's AT&T spelling)
-/
#guard_msgs in
asm_text_nasm bad_nop' from "../../tests/nasm/asmtext/bad/MANIFEST-nop-nasm" sha256 "71136f428b833bf9a4768cb40f78cdebc056fbddf4fc7f9025c5652c4cfe199a" allowed "../../tools/asmread/allowed-instructions.tsv"
/--
error: asm_text: shift.s:3: shift count 40 not in 0..31: 'shll $40, %eax'
-/
#guard_msgs in
asm_text bad_shift from "../../tests/nasm/asmtext/bad/MANIFEST-shift-att" sha256 "56859aa815c00368a0a4232a3e53e159fff4bfc8feb9f4091e7bff6064d1667c" allowed "../../tools/asmread/allowed-instructions.tsv"
/--
error: asm_text_nasm: shift.asm:3: 'shl eax, 40' (in AT&T: 'shll $40, %eax'): shift count 40 not in 0..31
-/
#guard_msgs in
asm_text_nasm bad_shift' from "../../tests/nasm/asmtext/bad/MANIFEST-shift-nasm" sha256 "2f517135c82290a735036783dd5c4ea5e714393c7544761953029613d4274b99" allowed "../../tools/asmread/allowed-instructions.tsv"
/--
error: asm_text: jump.s:3: jump to nowhere: no such label in the code
-/
#guard_msgs in
asm_text bad_jump from "../../tests/nasm/asmtext/bad/MANIFEST-jump-att" sha256 "c02b59c69ca23b47b4408ac6d6fecbada8674bf37ec8b9be4448581272623e5b" allowed "../../tools/asmread/allowed-instructions.tsv"
/--
error: asm_text_nasm: jump.asm:3: jump to nowhere: no such label in the code
-/
#guard_msgs in
asm_text_nasm bad_jump' from "../../tests/nasm/asmtext/bad/MANIFEST-jump-nasm" sha256 "2fa8d775c6cd07c2916e493c5837112ef3fd14ce605fc567cff780de106193dd" allowed "../../tools/asmread/allowed-instructions.tsv"
/--
error: asm_text: imm.s:3: immediate 2147483648 of a 64-bit operation must be a signed 32-bit number (or use movabsq): 'addq $0x80000000, %rax'
-/
#guard_msgs in
asm_text bad_imm from "../../tests/nasm/asmtext/bad/MANIFEST-imm-att" sha256 "e2a3f0997a4081127ef8a1a8a6ad19e66f19032eef9d3b43c059a269be640249" allowed "../../tools/asmread/allowed-instructions.tsv"
/--
error: asm_text_nasm: imm.asm:3: the immediate 2147483648 does not fit the sign-extended 32 bits of a 64-bit operation
-/
#guard_msgs in
asm_text_nasm bad_imm' from "../../tests/nasm/asmtext/bad/MANIFEST-imm-nasm" sha256 "359eaed85ebb579964af0280455a2c07ea6b14fd685a66ab2fe0b145bcea77c2" allowed "../../tools/asmread/allowed-instructions.tsv"
/--
error: asm_text: table.s:3: 'f(%rip)': no such table label
-/
#guard_msgs in
asm_text bad_table from "../../tests/nasm/asmtext/bad/MANIFEST-table-att" sha256 "e4242401f5f47f033346c2871578744c8331caccaa9e712816e4fe6e55f799c3" allowed "../../tools/asmread/allowed-instructions.tsv"
/--
error: asm_text_nasm: table.asm:3: '[rel f]': no such table label
-/
#guard_msgs in
asm_text_nasm bad_table' from "../../tests/nasm/asmtext/bad/MANIFEST-table-nasm" sha256 "9fbaf42fbe8d076ed09b6d941943ee4a17c01bf9e9c01fce732769319db0a001" allowed "../../tools/asmread/allowed-instructions.tsv"
/--
error: asm_text: label.s:2: a label stands alone on its line: 'f: retq'
-/
#guard_msgs in
asm_text bad_label from "../../tests/nasm/asmtext/bad/MANIFEST-label-att" sha256 "36a7cdd5547c98ce58621dc06ed24597f9de6e0182fd4230a3547ae41dc75ee8" allowed "../../tools/asmread/allowed-instructions.tsv"
/--
error: asm_text_nasm: label.asm:2: a label stands alone on its line
-/
#guard_msgs in
asm_text_nasm bad_label' from "../../tests/nasm/asmtext/bad/MANIFEST-label-nasm" sha256 "3698200a86d22597c5a0130fb615a2e836ce00f557bf46682d9c021123d31c93" allowed "../../tools/asmread/allowed-instructions.tsv"
-- NASM only: nasm 3.02 takes this as `inc byte [rax]`; the reader asks for the size
/--
error: asm_text_nasm: size.asm:3: the operation size of 'inc' is not specified: write byte, word, dword or qword on the memory operand
-/
#guard_msgs in
asm_text_nasm bad_size from "../../tests/nasm/asmtext/bad/MANIFEST-size-nasm" sha256 "f295f2689c82980dd77d6bd892ca1219945993a1ff2c38235d248ae0f2f287a4" allowed "../../tools/asmread/allowed-instructions.tsv"

/-! `%line` lines, which goose-goose is to write before the instructions of each Goose line, are empty
to `asm_text_nasm`: `tests/nasm/asmtext/line` holds the NASM twins again with `%line` lines among their
lines (on the first line, between a label and its instruction, two in a row, in the table part, on the
last line), and they declare the same terms. Positions, and the lines that errors name, are the files'
own lines, not the lines `%line` gives. -/

asm_text_nasm wl from "../../tests/nasm/asmtext/line/MANIFEST" sha256 "2cde1b7f59e99e1d04286f42fb6c0b64fe4134d813e4505c0a730918987e0c75" allowed "../../tools/asmread/allowed-instructions.tsv"

/--
info: with %line lines, asm_text_nasm declares the same 9 constants as without them
-/
#guard_msgs in
run_meta do
  let ns := `GrakenTests.Nasm.AsmTextTest
  let cs := sameConsts ++ [`rodata.add3, `rodata.qr_step, `rodata.sum4]
  for c in cs do
    unless (← getConstInfo (ns ++ `nasm ++ c)).value! == (← getConstInfo (ns ++ `wl ++ c)).value! do
      throwError "{c} differs with %line lines"
  logInfo m!"with %line lines, asm_text_nasm declares the same {cs.length} constants as without them"

example : wl.code = nasm.code := rfl
example : wl.code = att.code := rfl
example : wl.rodata = att.rodata := rfl

#guard wl.lines == [("add3.asm", 7), ("add3.asm", 9), ("add3.asm", 10), ("qr_step.asm", 5),
  ("qr_step.asm", 7), ("qr_step.asm", 8), ("qr_step.asm", 9), ("qr_step.asm", 11), ("qr_step.asm", 12),
  ("qr_step.asm", 14), ("qr_step.asm", 15), ("qr_step.asm", 16), ("qr_step.asm", 17), ("qr_step.asm", 19),
  ("sum4.asm", 6), ("sum4.asm", 8), ("sum4.asm", 9), ("sum4.asm", 10), ("sum4.asm", 11), ("sum4.asm", 14),
  ("sum4.asm", 15), ("sum4.asm", 16), ("sum4.asm", 17), ("sum4.asm", 19), ("sum4.asm", 20), ("sum4.asm", 22),
  ("sum4.asm", 24), ("sum4.asm", 25), ("sum4.asm", 26), ("sum4.asm", 27), ("sum4.asm", 28)]

-- the instruction after `%line 102+0 rcl.goose` is the file's line 8
/--
error: asm_text_nasm: line_rcl.asm:8: 'rcl rax, 1' (in AT&T: 'rclq $1, %rax'): the form is not allowed: [rclq	imm,r64]
-/
#guard_msgs in
asm_text_nasm bad_line_rcl from "../../tests/nasm/asmtext/bad/MANIFEST-line-rcl-nasm" sha256 "b7adba0d614bd7a935843c880e71f35ce28bab5f5b48c3a21ca263e844cb17dd" allowed "../../tools/asmread/allowed-instructions.tsv"
/--
error: asm_text_nasm: line_bad.asm:5: '%line N-M', a negative increment, is not supported (nasm takes it): %line N[+M] [file], with N and M in decimal
-/
#guard_msgs in
asm_text_nasm bad_line from "../../tests/nasm/asmtext/bad/MANIFEST-line-bad-nasm" sha256 "f3f787745985aa0fbd4e7b7fbb6879a883b991773dc589b18f193e8838aa0e38" allowed "../../tools/asmread/allowed-instructions.tsv"

end GrakenTests.Nasm.AsmTextTest
