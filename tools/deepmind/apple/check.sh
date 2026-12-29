#!/bin/sh
# The Apple silicon check of DeepMind's AArch64 model (Graken's own file, Apache 2.0;
# see NOTICE). On a Mac with Apple silicon: builds native.c with clang and the model's
# evaluator dm_apple_eval with lake, runs every instruction of forms.h on this processor
# CASES times on random inputs (SEED), and runs the same words on the same inputs in the
# model, through DeepMind's decode and execInstPure. The records go through a pipe; the
# log (every mismatch with its inputs, then one line per form and per family) is LOG,
# default .lake/apple-check.log in the package. Exits with dm_apple_eval's status: 0 when
# the model agrees with the processor on every case.
#
#   tools/deepmind/apple/check.sh [CASES [SEED [LOG]]]
set -eu
cases=${1:-4096}
seed=${2:-1}
if [ $# -gt 2 ]; then case $3 in /*) log=$3 ;; *) log=$PWD/$3 ;; esac; fi
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../.."
log=${log:-$PWD/.lake/apple-check.log}
[ "$(uname -sm)" = "Darwin arm64" ] || { echo "check.sh: needs macOS on Apple silicon" >&2; exit 2; }
mkdir -p .lake/apple
${CC:-clang} -O2 -Wall -Wextra -mcpu=apple-m1 -o .lake/apple/native "$here/native.c"
lake build dm_apple_eval >/dev/null
echo "$(sysctl -n machdep.cpu.brand_string), $(sw_vers -productName) $(sw_vers -productVersion),"\
  "$(${CC:-clang} --version | head -n 1); $cases cases per form, seed $seed" > "$log"
status=0
.lake/apple/native "$cases" "$seed" | .lake/build/bin/dm_apple_eval /dev/stdin >> "$log" || status=$?
sed -n '/^Families:/,$p' "$log"
echo "log: $log"
exit $status
