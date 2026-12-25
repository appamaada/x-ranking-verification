#!/bin/sh
# Run with "sh verify.sh" from a fresh checkout. No network downloads.
# Optional: NODE, X_FORMALIZE, FEED_ARCHIVE, PILOT_PYTHON.
set -eu
cd "$(dirname "$0")"
root=$PWD
stage=$(mktemp -d "${TMPDIR:-/tmp}/x-ranking.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
export CARGO_NET_OFFLINE=true
unset PYTHONOPTIMIZE
for tool in lean lake python3 rustc; do
  command -v "$tool" >/dev/null || { echo "Missing $tool" >&2; exit 1; }
done
NODE=${NODE:-$(command -v node || true)}
export NODE
if [ -z "$NODE" ]; then
  echo 'Node.js absent. Skipping JavaScript demo checks only.'
else
  "$NODE" --version
fi

# Stage clean copies so Lake builds never reuse old objects or modify the checkout.
# Four historical scripts include Node calls. Without Node omit just those calls,
# their JS comparisons and corresponding status lines in the temporary copies.
python3 - "$stage" <<'PY'
from pathlib import Path
import os, shutil, sys
dest = Path(sys.argv[1])
chapters = sorted(p.parent for p in Path('.').glob('*/lean-toolchain'))
assert len(chapters) == 10
for src in chapters + [Path('Feed-Pilot')]:
    target = dest / src
    shutil.copytree(src, target, ignore=shutil.ignore_patterns('.lake', '__pycache__', '.git'))
    for script in target.rglob('*.sh'):
        script.chmod(0o755)
    v = target / 'verify.sh'
    if os.environ.get('NODE') or not v.exists():
        continue
    omit = ('"${NODE:-node}" demo.mjs', 'cmp "$stage/three.out" "$stage/three.js"',
            'cmp "$stage/js" "$stage/lean"', "echo 'The interactive demo matched",
            'echo "Lean, Rust and the interactive demo agreed')
    v.write_text(''.join(line for line in v.read_text().splitlines(True) if not line.startswith(omit)))
PY
case "$stage" in /*) ;; *) stage="$root/$stage";; esac

run_chapter() {
  printf '\n=== %s ===\n' "$1"
  (cd "$stage/$1" && sh "$2")
}
for ch in Reply-Paradox First-Slot; do
  if [ -n "${X_FORMALIZE:-}" ]; then
    sh "$stage/$ch/scripts/verify.sh" "$X_FORMALIZE"
  else
    run_chapter "$ch" scripts/local.sh
  fi
  if [ -n "$NODE" ]; then "$NODE" "$stage/$ch/scripts/demo.mjs"; fi
done
run_chapter After-Scoring prove.sh
for ch in Thread-Choice Relevance Greatest-Upgrade Diminishing-Returns Relative-Drop Six-Measures Rolling-Windows; do
  run_chapter "$ch" verify.sh
done
if [ -n "$NODE" ]; then
  "$NODE" "$stage/Six-Measures/demo.mjs"
  "$NODE" "$stage/Rolling-Windows/check-demo.mjs"
fi
if [ -n "${X_FORMALIZE:-}" ]; then
  for ch in After-Scoring Thread-Choice Diminishing-Returns Relative-Drop Six-Measures; do
    sh "$stage/$ch/replay.sh" "$X_FORMALIZE"
  done
  sh "$root/Pull-Request/check.sh" "$X_FORMALIZE/vendor/x-algorithm"
  sh "$root/Pull-Request/verify-lean.sh" "$X_FORMALIZE"
  sh "$root/After-Scoring/paradox.sh" "$X_FORMALIZE/vendor/x-algorithm"
else
  echo 'Skipped upstream integrations. Set X_FORMALIZE to the prepared upstream checkout to include them.'
fi
if [ -n "${FEED_ARCHIVE:-}" ]; then
  "${PILOT_PYTHON:-python3}" -B "$stage/Feed-Pilot/pilot.py" "$FEED_ARCHIVE" > "$stage/results.csv"
  cmp "$stage/Feed-Pilot/results.csv" "$stage/results.csv"
  "${PILOT_PYTHON:-python3}" -B "$stage/Feed-Pilot/feeds.py" "$FEED_ARCHIVE" > "$stage/local.txt"
  cmp "$stage/Feed-Pilot/local.txt" "$stage/local.txt"
  echo 'Historical feed results match.'
else
  echo 'Skipped historical data replay. Set FEED_ARCHIVE to the original Figshare ZIP and provide pandas.'
fi
echo 'All selected checks passed.'
