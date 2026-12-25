#!/bin/sh
# Self-contained verification. The additional X replay runs separately.
set -eu
cd "$(dirname "$0")"
tc=$(cat lean-toolchain)
stage=$(mktemp -d "${TMPDIR:-/tmp}/thread-tests.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
lake "+$tc" build
lake "+$tc" env lean Audit.lean
rustc --version
rustc --edition 2024 -O compare.rs -o "$stage/compare"
"$stage/compare" > "$stage/rust"
lake "+$tc" build compare_lean
.lake/build/bin/compare_lean > "$stage/lean"
test "$(wc -l < "$stage/lean")" -eq 4096
cmp "$stage/rust" "$stage/lean"
echo 'Rust and Lean returned identical ordered IDs on 4096 fixtures, with and without eligibility exclusions.'
for c in checks deferred_checks; do
  rustc --edition 2024 -O --test "$c.rs" -o "$stage/$c"
  RUST_BACKTRACE=0 "$stage/$c" --test-threads=1 --show-output
done
"${NODE:-node}" demo.mjs
