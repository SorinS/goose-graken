#!/bin/bash
# Brings another export of DeepMind's code-verification into Graken, deliberately
# (Graken's own file, Apache 2.0; see NOTICE).
#
#   tools/deepmind/sync.sh [--apply] [--tree DIR]... [--map OLD=NEW]... COMMIT
#
# COMMIT is a commit of github.com/google-deepmind/code-verification: a SHA, a branch,
# a tag, or a ref such as refs/pull/27/head. The script clones the repository into a
# temporary directory (blobless, sparse: only the files it compares), and reports
# against tools/deepmind/MANIFEST, which names each DeepMind file in Graken, its path
# under DeepMind's engine directory (arm64-semantics/, asm-verify/ from PR #27 on) and
# its blob:
#
# - each file of the MANIFEST: unchanged, changed (lines added and removed, and the
#   imports it gains and loses), moved (found under its name elsewhere, or as --map
#   says), or gone;
# - the Lean and Markdown files COMMIT adds to the directories Graken takes whole: AsmCore/ and
#   Arm64/Trusted/, and each --tree DIR (for PR #27's experimental x86-64, say
#   --tree X86/Trusted --tree X86/Trusted.lean --tree X86.lean);
# - COMMIT's toolchain.
#
# Without --apply it changes nothing. With --apply it writes COMMIT's files into the
# working tree (changed files replaced, moved ones at their new paths, gone ones
# deleted, new ones of the whole directories added), rewrites the MANIFEST, and lists
# the imports of DeepMind's files that no file in Graken provides. It commits nothing:
# then lake build, fix what Lean 4.37.1 needs (marked as NOTICE says), update NOTICE,
# README and the lakefile's globs for moved modules, and commit.
set -euo pipefail
url=${DEEPMIND_URL:-https://github.com/google-deepmind/code-verification.git}
root=$(cd "$(dirname "$0")/../.." && pwd)
manifest=$root/tools/deepmind/MANIFEST
apply=0
trees="AsmCore Arm64/Trusted"
maps=""
while [ $# -gt 0 ]; do
    case $1 in
        --apply) apply=1; shift ;;
        --tree) trees="$trees ${2%/}"; shift 2 ;;
        --map) maps="$maps $2"; shift 2 ;;
        -h|--help) sed -n '2,30p' "$0"; exit 0 ;;
        -*) echo "sync.sh: unknown option $1" >&2; exit 2 ;;
        *) break ;;
    esac
done
[ $# = 1 ] || { echo "usage: sync.sh [--apply] [--tree DIR]... [--map OLD=NEW]... COMMIT" >&2; exit 2; }
ref=$1
old=$(awk -F'\t' '$1 == "commit" { print $2 }' "$manifest")
oldeng=$(awk -F'\t' '$1 == "engine" { print $2 }' "$manifest")
awk -F'\t' 'NF == 3' "$manifest" > "${TMPDIR:-/tmp}/graken-sync-entries.$$"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/graken-sync.XXXXXX")
mv "${TMPDIR:-/tmp}/graken-sync-entries.$$" "$tmp/entries"
trap 'rm -rf "$tmp"' EXIT
g() { git -C "$tmp/cv" "$@"; }
git clone --quiet --filter=blob:none --no-checkout "$url" "$tmp/cv"
g fetch --quiet --filter=blob:none origin "$old"
g fetch --quiet --filter=blob:none origin "$ref"
new=$(g rev-parse FETCH_HEAD)
neweng=""
for d in arm64-semantics asm-verify; do
    if g cat-file -e "$new:$d/AsmCore.lean" 2>/dev/null; then neweng=$d; break; fi
done
[ -n "$neweng" ] || { echo "sync.sh: $new has neither arm64-semantics/ nor asm-verify/" >&2; exit 1; }
g ls-tree -r --name-only "$new" "$neweng/" | sed "s#^$neweng/##" > "$tmp/newfiles"

# Where each file of the MANIFEST is in COMMIT: plan lines "status graken src newsrc blob".
: > "$tmp/plan"
ambiguous=0
while IFS=$'\t' read -r gp src blob; do
    newsrc=""
    for m in $maps; do [ "${m%%=*}" = "$src" ] && newsrc=${m#*=}; done
    if [ -z "$newsrc" ] && grep -qxF "$src" "$tmp/newfiles"; then newsrc=$src; fi
    if [ -z "$newsrc" ]; then
        # Moved: the files of COMMIT with the same name, and among them those whose
        # paths end like the old one's for the most directories.
        cands=$(awk -v p="$src" -F/ '
            BEGIN { n = split(p, q, "/") }
            $NF == q[n] { k = 0; while (k < n && k < NF && $(NF - k) == q[n - k]) k++
                          if (k > best) { best = k; out = $0 } else if (k == best) out = out "\n" $0 }
            END { if (out != "") print out }' "$tmp/newfiles")
        n=$(printf '%s\n' "$cands" | grep -c . || true)
        if [ "$n" = 1 ]; then newsrc=$cands
        elif [ "$n" -gt 1 ]; then
            echo "ambiguous: $src could be any of: $(echo $cands)" >&2
            ambiguous=1
        fi
    fi
    if [ -z "$newsrc" ]; then printf 'gone\t%s\t%s\t-\t%s\n' "$gp" "$src" "$blob"
    elif [ "$newsrc" != "$src" ]; then printf 'moved\t%s\t%s\t%s\t%s\n' "$gp" "$src" "$newsrc" "$blob"
    else printf 'same\t%s\t%s\t%s\t%s\n' "$gp" "$src" "$newsrc" "$blob"
    fi >> "$tmp/plan"
done < "$tmp/entries"
# New Lean and Markdown files of the directories taken whole (a --tree may also name one
# file); DeepMind's per-package Lake files stay out.
for t in $trees; do
    awk -v t="$t" '(index($0, t "/") == 1 && /\.(lean|md)$/) || $0 == t' "$tmp/newfiles"
done | sort -u | while read -r f; do
    awk -F'\t' -v f="$f" '$4 == f { found = 1 } END { exit !found }' "$tmp/plan" ||
        printf 'new\t%s\t-\t%s\t-\n' "$f" "$f"
done >> "$tmp/plan"

# Fetch every blob compared, in two batches (a sparse checkout of each commit).
{
    awk -F'\t' '$3 != "-" { print "/'"$oldeng"'/" $3 } $4 != "-" { print "/'"$neweng"'/" $4 }' "$tmp/plan"
    echo "/$neweng/lean-toolchain"
} | sort -u > "$tmp/sparse"
g sparse-checkout init --no-cone
g sparse-checkout set --no-cone --stdin < "$tmp/sparse"
g checkout --quiet "$old"
g checkout --quiet "$new"

imports() {
    { grep -E '^[[:space:]]*(public |private )?(meta )?import ' || true; } |
        sed -E 's/^[[:space:]]*(public |private )?(meta )?import //' | tr ' ' '\n' | { grep . || true; } | sort -u
}
echo "DeepMind code-verification: $old ($oldeng/) -> $new ($neweng/)"
echo "toolchain: $(g show "$new:$neweng/lean-toolchain"); Graken's: $(cat "$root/lean-toolchain")"
nsame=0
while IFS=$'\t' read -r st gp src newsrc blob; do
    case $st in
        gone) echo "  gone     $gp"; continue ;;
        new) echo "  new      $newsrc"; continue ;;
    esac
    nb=$(g rev-parse "$new:$neweng/$newsrc")
    if [ "$st" = same ] && [ "$nb" = "$blob" ]; then nsame=$((nsame + 1)); continue; fi
    ns=$(g diff --numstat "$blob" "$nb" | awk '{ print "+" $1 " -" $2 }')
    [ -n "$ns" ] || ns="+0 -0"
    imp=""
    case $src in
        *.lean)
            g cat-file blob "$blob" | imports > "$tmp/i.old"
            g cat-file blob "$nb" | imports > "$tmp/i.new"
            imp=$(comm -13 "$tmp/i.old" "$tmp/i.new" | sed 's/^/+/'; comm -23 "$tmp/i.old" "$tmp/i.new" | sed 's/^/-/')
            [ -z "$imp" ] || imp="  imports: $(echo $imp)"
            ;;
    esac
    if [ "$st" = moved ]; then echo "  moved    $src -> $newsrc  $ns$imp"
    else echo "  changed  $gp  $ns$imp"
    fi
done < "$tmp/plan"
echo "  unchanged: $nsame files"

[ $apply = 1 ] || exit 0
[ $ambiguous = 0 ] || { echo "sync.sh: give --map for the ambiguous files first" >&2; exit 1; }
{
    sed -n '1,3p' "$manifest"
    printf 'commit\t%s\nengine\t%s\n' "$new" "$neweng"
} > "$tmp/manifest"
while IFS=$'\t' read -r st gp src newsrc blob; do
    case $st in
        gone) rm -f "$root/$gp"; continue ;;
        moved) [ "$gp" = "$src" ] && { rm -f "$root/$gp"; gp=$newsrc; } ;;
    esac
    mkdir -p "$(dirname "$root/$gp")"
    g cat-file blob "$new:$neweng/$newsrc" > "$root/$gp"
    printf '%s\t%s\t%s\n' "$gp" "$newsrc" "$(g rev-parse "$new:$neweng/$newsrc")" >> "$tmp/manifest"
done < "$tmp/plan"
cp "$tmp/manifest" "$manifest"
# The imports of DeepMind's Lean files that no file in Graken provides.
awk -F'\t' 'NF == 3 && $1 ~ /\.lean$/ { print $1 }' "$manifest" | while read -r f; do
    imports < "$root/$f"
done | sort -u | while read -r m; do
    case $m in Lean|Lean.*|Std|Std.*|Init|Init.*|Lake|Lake.*) continue ;; esac
    [ -f "$root/$(echo "$m" | tr . /).lean" ] || echo "  unresolved import: $m"
done
echo "applied; now lake build, then NOTICE, README and the lakefile's globs, and commit"
