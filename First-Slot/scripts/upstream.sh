#!/bin/sh
# Rebuild all three scorers side-by-side without writing into either checkout.
set -eu
root=$(CDPATH= cd -- "$(dirname "$0")/.." && pwd)
xf=${1:-"$HOME/x-formalize"}
xf=$(CDPATH= cd -- "$xf" && pwd)
x="$xf/vendor/x-algorithm"
check_pin() {
  test "$(git -C "$1" rev-parse HEAD)" = "$2" || {
    echo "Expected $1 to be at $2" >&2; exit 1
  }
  printf 'Source %s at %s\n' "$1" "$2"
}
check_pin "$xf" ed4238b3299c82c44b2d837b2315d9337d9e3ce1
check_pin "$x" 0045f531483f4797cfba9f326aa1faec5931761d
stage=$(mktemp -d "${TMPDIR:-/tmp}/reply-paradox.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
# Export the checked-in objects so local edits cannot contaminate the test.
git -C "$xf" archive --output="$stage/xf.tar" HEAD aeneas/value_model
git -C "$x" archive --output="$stage/x.tar" HEAD xai-value-model
mkdir -p "$stage/vendor/x-algorithm" "$stage/vendor/fixed" "$stage/vendor/first-slot"
tar -xf "$stage/xf.tar" -C "$stage"
tar -xf "$stage/x.tar" -C "$stage/vendor/x-algorithm"
tar -xf "$stage/x.tar" -C "$stage/vendor/fixed"
(cd "$stage/vendor/fixed" && git apply --check "$root/patches/score-order.patch" &&
  git apply "$root/patches/score-order.patch")
tar -xf "$stage/x.tar" -C "$stage/vendor/first-slot"
(cd "$stage/vendor/first-slot" && git apply --check "$root/patches/first-slot.patch" &&
  git apply "$root/patches/first-slot.patch")
cd "$stage/aeneas/value_model"
printf '\n' >> tests/differential.rs
cat "$root/integrations/Regression.rs" >> tests/differential.rs
cargo test --offline --release --features f64 --test differential -- --nocapture --test-threads=1
