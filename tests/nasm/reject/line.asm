; %line lines that the reader refuses, each assembled alone after 'bits 64' and 'default rel'
; (tools/nasm/fixtures.py records nasm's verdict): first those nasm refuses, then those it takes
; whose meaning would be a guess, or that the reader does not read as one line.
%line
%line abc
%line -5
%line +5
%line+5
%line 5+
%line 5+ 1
%line 5+-1
%line 5file
%line 5+0file
%line 5.0
%line 5e3
%line5
% line 5
#line 5
%line 0x10
%line 10h
%line 1_000
%line $5
%line 2147483648
%line 5+2147483648 f.goose
%line 99999999999999999999999
%line 5-1
%line 5 +1
%line 5 -1
%line 5"f.goose"
%line 5 "abc
%line 5 ''
%line 5 "f.goose" 1 3
%line 5 `f.goose`
%line 5 a'b.goose
%line 5 a%b.goose
%line 5 café.goose
%line 5 f.goose\
# 5 "f.goose"
