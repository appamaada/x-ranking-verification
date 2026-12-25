#!/bin/sh
# Reproduce the numbers in https://github.com/xai-org/x-algorithm/pull/310
# Usage: sh Pull-Request/check.sh /path/to/x-algorithm
# Needs Git, tar and Rust 1.88 or later. Leaves the checkout unchanged.
set -eu
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
x=${1:?Give the path to a checkout of xai-org/x-algorithm}
x=$(CDPATH= cd -- "$x" && pwd)
pin=303c941ad2758d42e51c1224782d25782e9dcdb6
git -C "$x" cat-file -e "$pin^{commit}" 2>/dev/null || {
  echo "Run git -C $x fetch origin $pin first" >&2; exit 1
}
stage=$(mktemp -d "${TMPDIR:-/tmp}/pull-request.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT

# Three copies of X's scorer. As published, with the pull request, and with
# the patch that First Slot tests against the Lean definitions.
git -C "$x" archive --output="$stage/x.tar" "$pin" xai-value-model \
  vm-ranker/params.rs vm-ranker/scoring/value_model.rs home-mixer/scorers/value_model.rs \
  home-mixer/params/param.rs
for copy in published changed proven; do
  mkdir "$stage/$copy"
  tar -xf "$stage/x.tar" -C "$stage/$copy"
done
(cd "$stage/changed" && git apply "$root/exempt-best-post.patch")
(cd "$stage/proven" && git apply "$root/../First-Slot/patches/first-slot.patch")

cd "$stage"
cp "$root/check.rs" "$root/upstream.rs" .
rustc --version
# Stand-ins for two dependencies. X uses md5 only to perturb weights, which is off.
echo 'pub type FxHashMap<K, V> = std::collections::HashMap<K, V>;' > rustc_hash.rs
echo 'pub fn compute<T: AsRef<[u8]>>(_: T) -> [u8; 16] { unreachable!() }' > md5.rs
for dep in rustc_hash md5; do
  rustc --edition 2024 --crate-type=rlib --crate-name "$dep" "$dep.rs" -o "lib$dep.rlib"
done
deps='--extern rustc_hash=librustc_hash.rlib --extern md5=libmd5.rlib'
for copy in published changed proven; do
  echo '#![allow(dead_code)]' > "$copy/lib.rs"
  for module in inputs phoenix_scores weights scoring; do
    printf '#[path = "xai-value-model/%s.rs"]\npub mod %s;\n' "$module" "$module" >> "$copy/lib.rs"
  done
  rustc --edition 2024 -O --crate-type=rlib --crate-name "$copy" "$copy/lib.rs" $deps -o "lib$copy.rlib"
done
rustc --edition 2024 -O --test --crate-name tests changed/lib.rs $deps -o tests
./tests --test-threads=1
# Use the published feature defaults and both parameter-to-weight mappings.
sed -n '/^pub fn weights_from_params(/,/^}/p' published/vm-ranker/scoring/value_model.rs > default_weights.rs
sed -n '503,662p;932,950p' published/home-mixer/params/param.rs > home_params.rs
sed -n '/^pub(crate) fn weights_for(/,/^}/p' published/home-mixer/scorers/value_model.rs > home_weights.rs
# Test the very same binary64 encodings that the proof uses.
sed -nE 's/^def ([a-z]+) : Nat := (0x[0-9a-f]+).*/pub const \1: u64 = \2;/p' \
  "$root/Lean/Upstream.lean" > encodings.rs
rustc --edition 2024 -O --test upstream.rs -L . --extern published=libpublished.rlib \
  --extern changed=libchanged.rlib -o upstream
./upstream --test-threads=1
rustc --edition 2024 -O check.rs -L . --extern published=libpublished.rlib \
  --extern changed=libchanged.rlib --extern proven=libproven.rlib -o check
./check > actual
cat actual
cmp "$root/results.txt" actual
echo 'Every number matches results.txt.'
