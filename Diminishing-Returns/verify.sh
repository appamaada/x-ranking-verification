#!/bin/sh
set -eu
cd "$(dirname "$0")"
tc=$(cat lean-toolchain)
stage=$(mktemp -d "${TMPDIR:-/tmp}/diminishing.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
lake "+$tc" build
lake "+$tc" env lean Audit.lean > "$stage/axioms"
cat "$stage/axioms"
python3 - "$stage/axioms" <<'PY'
import re,sys
entries=re.findall(r'depends on axioms: \[([^\]]*)\]',open(sys.argv[1]).read())
assert len(entries)==open('Audit.lean').read().count('#print axioms')>=28
for e in entries:
    assert set(e.split(', ')) <= {'propext','Quot.sound','Classical.choice'},e
print(f'Checked {len(entries)} axiom reports.')
PY
python3 -B check_optimizer.py
python3 -B fixtures.py "$stage"
lake "+$tc" env lean --run Compare.lean < "$stage/in" > "$stage/actual"
test "$(wc -l < "$stage/actual")" -eq 2698
cmp "$stage/expected" "$stage/actual"
echo 'Lean and the matching solver agreed on the exact utility, winning page ID and ordered tweet IDs on 2698 inputs.'
python3 -B policies.py > "$stage/policies"
lake "+$tc" env lean --run CheckPolicies.lean > "$stage/policies.lean"
test "$(wc -l < "$stage/policies")" -eq 2458
cmp "$stage/policies" "$stage/policies.lean"
echo 'Lean matched 1458 independent selections and 1000 three-tweet choices.'
"${NODE:-node}" demo.mjs
echo 'Verification passed. Run ./replay.sh separately to test the pinned Rust components.'
