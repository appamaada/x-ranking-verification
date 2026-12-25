#!/bin/sh
set -eu
cd "$(dirname "$0")"
tc=$(cat lean-toolchain)
stage=$(mktemp -d "${TMPDIR:-/tmp}/greatest.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
lake "+$tc" build
lake "+$tc" env lean Audit.lean > "$stage/axioms"
cat "$stage/axioms"
python3 - "$stage/axioms" <<'PY'
import re,sys
entries=re.findall(r'depends on axioms: \[([^\]]*)\]',open(sys.argv[1]).read())
assert len(entries)==open('Audit.lean').read().count('#print axioms')>=30
for e in entries:
    assert set(e.split(', ')) <= {'propext','Quot.sound','Classical.choice'},e
PY
rustc --version
python3 fixtures.py "$stage"
for n in three four; do
  rustc --edition 2024 -D warnings -O "$n.rs" -o "$stage/$n"
  "$stage/$n"
  "$stage/$n" --fixtures < "$stage/$n.in" > "$stage/$n.out"
  lake "+$tc" env lean --run Compare.lean < "$stage/$n.in" > "$stage/$n.lean"
  test "$(wc -l < "$stage/$n.in")" -eq "$(wc -l < "$stage/$n.lean")"
  cmp "$stage/$n.out" "$stage/$n.lean"
  echo "Ordered IDs match Lean on $(wc -l < "$stage/$n.in" | tr -d ' ') $n-author fixtures."
done
"${NODE:-node}" demo.mjs < "$stage/three.in" > "$stage/three.js"
cmp "$stage/three.out" "$stage/three.js"
echo 'The interactive demo matched the seven-tweet fixtures. Simulated control tests passed.'
echo 'Verification passed.'
