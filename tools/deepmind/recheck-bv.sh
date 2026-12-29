#!/bin/sh
# Re-checks the theorems that bv_kernel proves in GrakenTests/BvKernel.lean, with
# everything they depend on, in checkers independent of Lean's own kernel, as
# goose-lean's asm/recheck.sh re-checks its theorems: lean4export (the
# toolchain's leanexport) writes their closure, and con-leche (written in Lean,
# with a Lean proof that it never accepts a proof of False) and con-ron (in
# Rust), which ship with the toolchain, must each accept it in their --verified
# mode, which accepts only Lean's three standard axioms.
#
# Run after lake build, from anywhere. The export is written to OUT (default
# .lake/recheck-bv.ndjson in the package).
#
#   tools/deepmind/recheck-bv.sh [OUT]
set -e
if [ $# -gt 0 ]; then case $1 in /*) out=$1 ;; *) out=$PWD/$1 ;; esac; fi
cd "$(dirname "$0")/../.."
out=${out:-.lake/recheck-bv.ndjson}
module=GrakenTests.BvKernel
# The theorems are the file's own: every line that starts with "theorem".
names=$(sed -n 's/^theorem \([A-Za-z0-9_]*\).*/GrakenTests.BvKernel.\1/p' GrakenTests/BvKernel.lean)
[ -n "$names" ] || { echo "recheck-bv.sh: no theorems in GrakenTests/BvKernel.lean" >&2; exit 1; }
bin=$(lake env lean --print-prefix)/bin
# shellcheck disable=SC2086
lake env "$bin/leanexport" $module -- $names > "$out"
# leanexport exits 0 even for a name it does not know, writing an export
# without it, which every checker accepts: the theorems must be in it.
for name in $names; do
    short=${name##*.}
    grep -q "\"$short\"" "$out" || { echo "recheck-bv.sh: $name is not in $out" >&2; exit 1; }
done
echo "export: $(echo "$names" | wc -w | tr -d ' ') theorems, $(wc -c < "$out" | tr -d ' ') bytes, $(wc -l < "$out" | tr -d ' ') lines"
"$bin/con-leche" --verified "$out"
"$bin/con-ron" --verified "$out"
