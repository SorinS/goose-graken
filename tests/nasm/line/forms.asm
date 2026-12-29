%line 5
; Every form of %line in GrakenTests/Nasm/Line.lean, each before an instruction
bits 64
%line 5+0 qr_step.goose
    nop
%line 12+1 src/goose/qr_step.goose
    add eax, 1
%LINE 7+2 "a b.goose"
    add eax, 2
  %Line 8 'q;x.goose' ; a comment
    add eax, 3
	%line	9+0	C:\src\f.goose
    add eax, 4
%line 007+010 dir/sub  dir/f.goose  ; blanks
    add eax, 5
%line 0
    add eax, 6
%line 2147483647+0 1.goose
    ret
