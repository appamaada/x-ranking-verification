#!/bin/sh
set -eu
cd "$(dirname "$0")"
tc=$(cat lean-toolchain)
stage=$(mktemp -d "${TMPDIR:-/tmp}/relative-check.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
lean "+$tc" --version
lean "+$tc" Relative.lean > "$stage/concrete"
lean "+$tc" General.lean > "$stage/general"
cat "$stage/concrete" "$stage/general"
python3 - "$stage/concrete" "$stage/general" <<'PY'
import re,sys
for path,src in zip(sys.argv[1:],('Relative.lean','General.lean')):
    entries=re.findall(r'depends on axioms: \[([^\]]*)\]',open(path).read())
    assert len(entries)==open(src).read().count('#print axioms')>0
    for e in entries:
        assert set(e.split(', ')) <= {'propext','Quot.sound','Classical.choice'},e
PY
python3 -B examples.py
