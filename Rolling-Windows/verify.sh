#!/bin/sh
set -eu
cd "$(dirname "$0")"
stage=$(mktemp -d "${TMPDIR:-/tmp}/rolling.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
export LEAN_PATH="$stage"
tc=$(cat lean-toolchain)
lean "+$tc" --version
for mod in Optimizer Arbitrary Counterexample Reduction Windows Semantics Frontier Counts Main Spacing; do
  echo "Checking $mod.lean"
  lean "+$tc" -DwarningAsError=true -o "$stage/$mod.olean" "$mod.lean"
done
lean "+$tc" -DwarningAsError=true Audit.lean > "$stage/report"
cat "$stage/report"
python3 -B - "$stage/report" <<'PY'
from pathlib import Path
import re,sys
report=Path(sys.argv[1]).read_text()
calls=Path('Audit.lean').read_text().count('#print axioms')
entries=re.findall(r'depends on axioms: \[([^\]]*)\]|does not depend on any axioms',report)
if len(entries)!=calls or not calls: raise SystemExit('Missing axiom reports')
for e in entries:
    if set(filter(None,re.split(r',\s*',e))) - {'propext','Quot.sound','Classical.choice'}:
        raise SystemExit('Unexpected axiom: '+e)
print(f'Checked {calls} axiom reports.')
PY
lean "+$tc" -DwarningAsError=true --run Run.lean
python3 -B replay.py --check
