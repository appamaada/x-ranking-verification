#!/bin/sh
# With REEXTRACT=1, translate the actual patched scorer and require an
# identical Aeneas file. Otherwise replay the checked-in extraction.
set -eu
root=$(CDPATH= cd -- "$(dirname "$0")/.." && pwd)
xf=$(CDPATH= cd -- "${1:?Pass the path to the prepared x-formalize checkout}" && pwd)
lean_root=$xf/aeneas/lean
tc=leanprover/lean4:v4.36.0
stage=$(mktemp -d "${TMPDIR:-/tmp}/x-rounding.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
cd "$stage"
mkdir ReplyParadox
cp "$root"/First-Slot/ReplyParadox/*.lean ReplyParadox/
cp "$root"/Pull-Request/Lean/*.lean .
test "$(git -C "$lean_root/.lake/packages/aeneas" rev-parse HEAD)" = 0a8562fa5bf989a4ecfd7d89af51f6b70509142b

if [ "${REEXTRACT:-0}" = 1 ]; then
  x=$xf/vendor/x-algorithm
  pin=303c941ad2758d42e51c1224782d25782e9dcdb6
  git -C "$x" archive --output="$stage/x.tar" "$pin" xai-value-model
  tar -xf x.tar
  git apply --include='xai-value-model/*' "$root/Pull-Request/exempt-best-post.patch"
  mkdir -p crate/src
  for module in inputs weights phoenix_scores scoring; do
    cp "xai-value-model/$module.rs" crate/src/
  done
  (
    cd crate
    cat > Cargo.toml <<'TOML'
[package]
name = "rounding"
version = "0.1.0"
edition = "2024"
TOML
    # The public crate has no manifest. These dependency stand-ins are
    # outside the transitive call graph of rescore_pair.
    cat > src/lib.rs <<'RS'
#![allow(dead_code)]
pub mod inputs;
pub mod weights;
pub mod phoenix_scores;
mod rustc_hash {
    pub type FxHashMap<K, V> = std::collections::HashMap<K, V>;
}
extern crate self as md5;
pub fn compute<T: AsRef<[u8]>>(_: T) -> [u8; 16] { unreachable!() }
include!("scoring.rs");
RS
    export CARGO_NET_OFFLINE=true RUSTUP_TOOLCHAIN=nightly-2026-11-25
    charon cargo --preset=aeneas --start-from crate::rescore_pair >charon.log 2>&1 ||
        { tail -40 charon.log; exit 1; }
    aeneas -backend lean rounding.llbc >aeneas.log 2>&1 ||
        { tail -40 aeneas.log; exit 1; }
    cmp Rounding.lean ../Rounding.lean
    echo 'Fresh Charon/Aeneas output matches the checked-in extraction byte for byte.'
  )
else
  echo 'Replaying checked-in Aeneas output. Set REEXTRACT=1 to regenerate it.'
fi
lp=$(cd "$lean_root" && lake "+$tc" env printenv LEAN_PATH)
export LEAN_PATH="$stage:$lp"
for m in Repair Duels Connection Bound Swap TopK Total Binary64 Guarded; do
  lean "+$tc" -o "ReplyParadox/$m.olean" "ReplyParadox/$m.lean"
done
for m in Rounding GuardProof PairProof Bridge Upstream; do
  lean "+$tc" -o "$m.olean" "$m.lean"
done
lean "+$tc" Audit.lean > audit.txt
cat audit.txt
if grep -E 'sorryAx|ofReduceBool|trustCompiler' audit.txt; then exit 1; fi
