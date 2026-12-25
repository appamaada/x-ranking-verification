#!/bin/sh
set -eu
cd "$(dirname "$0")"
tc=$(cat lean-toolchain)
stage=$(mktemp -d "${TMPDIR:-/tmp}/pareto.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
export LEAN_PATH="$stage"
lean "+$tc" --version
lean "+$tc" -o "$stage/Pareto.olean" Pareto.lean
lean "+$tc" -o "$stage/Examples.olean" Examples.lean
for module in Audit Spacing Parameters; do
  lean "+$tc" "$module.lean" > "$stage/$module"
  cat "$stage/$module"
done
python3 - "$stage" <<'PY'
import re,sys
from pathlib import Path
n=0
for mod in ['Audit','Spacing','Parameters']:
    log=(Path(sys.argv[1])/mod).read_text()
    entries=re.findall(r"depends on axioms: \[([^\]]*)\]|does not depend on any axioms",log)
    assert 'sorryAx' not in log and 'warning:' not in log, log
    assert len(entries)==Path(mod+'.lean').read_text().count('#print axioms')>0,(mod,len(entries))
    for e in entries:
        assert set(filter(None,e.split(', '))) <= {'propext','Quot.sound','Classical.choice'},e
    n+=len(entries)
print(f'Checked {n} axiom reports.')
PY
lean "+$tc" --run Run.lean
