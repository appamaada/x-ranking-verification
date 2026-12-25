#!/bin/sh
# Use the two explicitly pinned checkouts, leaving both unchanged.
set -eu
root=$(CDPATH= cd -- "$(dirname "$0")/.." && pwd)
xf=${1:-"$HOME/x-formalize"}
xf=$(CDPATH= cd -- "$xf" && pwd)
lake_dir="$xf/aeneas/lean"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/reply-verify.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT

cd "$root"
./scripts/local.sh
REPLY_VECTORS="$tmp/rust.txt" ./scripts/upstream.sh "$xf"
test -f "$lake_dir/.lake/build/lib/lean/ValueModel/LabelWindow.olean" || {
  echo "Build the ValueModel.LabelWindow target in $lake_dir first (see README)." >&2; exit 1
}
git -C "$xf" diff --quiet HEAD -- aeneas/lean || {
  echo "x-formalize extraction sources have local changes. Use a clean checkout." >&2; exit 1
}
cd "$lake_dir"
tc=$(cat lean-toolchain)
# Use the environment of the pinned Lake project, compiling the other modules
# into scratch space. Lean resolves a module prefix in a single search root.
mkdir "$tmp/ValueModel"
cp .lake/build/lib/lean/ValueModel/* "$tmp/ValueModel/"
cp ValueModel/*.lean "$tmp/ValueModel/"
cp "$root"/integrations/*.lean "$tmp/"
lp=$(lake "+$tc" env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$lp"
cd "$tmp"
for mod in ValueModel/Laws ValueModel/Batch ValueModel/Sorted ValueModel/Creators AgainstAeneas Generic Swap Replay; do
  echo "Checking $mod"
  lean "+$tc" -o "$mod.olean" "$mod.lean"
done
lean "+$tc" --run Replay.lean > lean.txt
test "$(wc -l < rust.txt)" -eq 512
cmp lean.txt rust.txt
echo 'Lean and Rust agree bit for bit across all three policies on all 512 batches.'
lean "+$tc" AuditIntegration.lean
