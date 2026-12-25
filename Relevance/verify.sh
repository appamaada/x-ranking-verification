#!/bin/sh
set -eu
cd "$(dirname "$0")"
tc=$(cat lean-toolchain)
stage=$(mktemp -d "${TMPDIR:-/tmp}/relevance.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
lake "+$tc" build
lake "+$tc" env lean Audit.lean > "$stage/axioms"
cat "$stage/axioms"
python3 - "$stage/axioms" <<'PY'
import re,sys
entries=re.findall(r'depends on axioms: \[([^\]]*)\]',open(sys.argv[1]).read())
assert len(entries)>=35
for e in entries:
    assert set(e.split(', ')) <= {'propext','Quot.sound','Classical.choice'},e
PY
rustc --version
rustc --edition 2024 -D warnings -O --test best_pair.rs -o "$stage/best_pair"
"$stage/best_pair"
rustc --edition 2024 -D warnings -O witness.rs -o "$stage/witness"
"$stage/witness"
rustc --edition 2024 -D warnings -O compare.rs -o "$stage/compare"
"$stage/compare" > "$stage/rust"
lake "+$tc" env lean --run Compare.lean > "$stage/lean"
"${NODE:-node}" demo.mjs > "$stage/js"
test "$(wc -l < "$stage/lean")" -eq 6561
cmp "$stage/rust" "$stage/lean"
cmp "$stage/js" "$stage/lean"
echo "Lean, Rust and the interactive demo agreed on both selectors' ordered tweet IDs on all 6561 profiles."
python3 -B experiments/test_synthesis.py
echo 'Verification passed.'
