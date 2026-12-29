#!/bin/bash
# Reviews the DeepMind files that tools/deepmind/MANIFEST names, as they were reviewed
# before Graken first built them, and as each sync should be before lake build (Graken's
# own file, Apache 2.0; see NOTICE):
#
# - every Lean file carries Google's copyright and licence header, and no file another
#   notice (the README files have none);
# - none names the AGPL (libsignal's code under third_party/ must never come in);
# - every line of their Lean files that can act when Lean elaborates them, beyond ordinary
#   definitions and proofs: initialize, run_cmd and its kin, #eval and #guard, IO
#   (files, processes, the environment), new syntax and elaborators, extern, unsafe and
#   implemented_by, native_decide and ofReduceBool.
#
# The last list is for a person to read: elaboration code is fine when it does what it
# says. Exits with 1 if a header is missing or the AGPL is named.
#
#   tools/deepmind/review.sh
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
files=$(awk -F'\t' 'NF == 3 { print $1 }' tools/deepmind/MANIFEST)
lean=$(echo "$files" | grep '\.lean$' || true)
bad=0
echo "Headers and notices ($(echo "$files" | wc -l | tr -d ' ') files):"
for f in $lean; do
    grep -q 'Copyright [0-9]* Google LLC' "$f" || { echo "  no Google header: $f"; bad=1; }
done
# shellcheck disable=SC2086
grep -nE 'Copyright|\(c\)|©|SPDX|[Ll]icen[cs]ed under' $files |
    grep -vE 'LICENSES/|Copyright [0-9]+ Google LLC|All code is licensed under the Apache License' |
    sed 's/^/  other notice: /' || true
# shellcheck disable=SC2086
if grep -lE 'AGPL|Affero' $files; then echo "  the files above name the AGPL"; bad=1; fi
echo "Lines that act at elaboration ($(echo "$lean" | wc -l | tr -d ' ') Lean files):"
# shellcheck disable=SC2086
grep -nE '(^|[^A-Za-z_.])(initialize|builtin_initialize|run_cmd|run_elab|run_meta|#eval|#guard|IO\.Process|IO\.FS|IO\.getEnv|IO\.appPath|findSysroot|syntax|macro|macro_rules|elab|elab_rules|term_elab|command_elab|tactic|simproc|dsimproc|extern|implemented_by|unsafe|native_decide|ofReduceBool|addAndCompile|evalExpr)([^A-Za-z_]|$)' $lean |
    grep -vE '^[^:]+:[0-9]+:[[:space:]]*(--|/-|-/|`)' |
    grep -vE ':[[:space:]]*[-/]?[[:space:]]*[A-Z`(].*[.,:;)]$' |
    sed 's/^/  /' || true
exit $bad
