#!/bin/sh
# The silicon check of DeepMind's AArch64 model (Graken's own file, Apache 2.0; see NOTICE). On
# an AArch64 processor, macOS on Apple silicon or Linux on arm64: builds native.c with the C
# compiler CC (default clang on macOS, cc on Linux) and the model's evaluator dm_silicon_eval with
# lake, runs every instruction of forms.h and sve.h that this processor has CASES times on random
# inputs (SEED), and runs the same words on the same inputs in the model, through DeepMind's
# decode and execInstPure. The records go through a pipe; the log (the processor, the features
# and vector length native found, every mismatch with its inputs, then one line per form and per
# family) is LOG, default .lake/silicon-check.log in the package. Exits with dm_silicon_eval's
# status: 0 when the model agrees with the processor on every case.
#
#   tools/deepmind/silicon/check.sh [CASES [SEED [LOG]]]
set -eu
cases=${1:-4096}
seed=${2:-1}
if [ $# -gt 2 ]; then case $3 in /*) log=$3 ;; *) log=$PWD/$3 ;; esac; fi
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../.."
log=${log:-$PWD/.lake/silicon-check.log}
case "$(uname -sm)" in
  "Darwin arm64")
    cc=${CC:-clang}; cflags=-mcpu=apple-m1
    cpu=$(sysctl -n machdep.cpu.brand_string)
    os="$(sw_vers -productName) $(sw_vers -productVersion)" ;;
  "Linux aarch64")
    cc=${CC:-cc}; cflags=
    cpu=$(lscpu | sed -n 's/^Model name: *//p' | head -n 1)
    os="$(. /etc/os-release && echo "$PRETTY_NAME"), Linux $(uname -r)" ;;
  *) echo "check.sh: needs macOS on Apple silicon or Linux on arm64" >&2; exit 2 ;;
esac
mkdir -p .lake/silicon
# shellcheck disable=SC2086
$cc -O2 -Wall -Wextra $cflags -o .lake/silicon/native "$here/native.c"
lake build dm_silicon_eval >/dev/null
status=0
.lake/silicon/native "$cases" "$seed" 2>.lake/silicon/native.err |
  .lake/build/bin/dm_silicon_eval /dev/stdin > .lake/silicon/eval.out || status=$?
{
  echo "$cpu, $os, $($cc --version | head -n 1); $cases cases per form, seed $seed"
  cat .lake/silicon/native.err
  cat .lake/silicon/eval.out
} > "$log"
sed -n '/^Families:/,$p' "$log"
echo "log: $log"
exit $status
