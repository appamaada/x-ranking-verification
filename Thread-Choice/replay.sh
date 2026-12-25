#!/bin/sh
# Compile only the pinned source files required for this controlled replay.
set -eu
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
xf=${1:-"$HOME/x-formalize"}
x=${2:-"$xf/vendor/x-algorithm"}
xf_pin=ed4238b3299c82c44b2d837b2315d9337d9e3ce1
x_pin=0045f531483f4797cfba9f326aa1faec5931761d
stage=$(mktemp -d "${TMPDIR:-/tmp}/thread-choice.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT

# Export the specified objects. Ignore working-tree edits and current branches.
git -C "$xf" archive --output="$stage/xf.tar" "$xf_pin" \
  aeneas/value_model/stubs aeneas/value_model/tests/differential.rs
git -C "$x" archive --output="$stage/x.tar" "$x_pin" xai-value-model \
  home-mixer/filters/dedup_conversation_filter.rs \
  home-mixer/filters/vf_filter.rs home-mixer/filters/ancillary_vf_filter.rs \
  home-mixer/filters/ancestor_video_filter.rs home-mixer/models/candidate.rs \
  home-mixer/selectors/top_k_score_selector.rs home-mixer/params/config.rs \
  candidate-pipeline/selector.rs candidate-pipeline/filter.rs

cd "$stage"
tar -xf xf.tar
tar -xf x.tar
cp "$root/replay.rs" "$root/choice.rs" "$root/deferred.rs" .
mkdir -p proposed/xai-value-model
cp xai-value-model/scoring.rs proposed/xai-value-model/
(cd proposed && git apply --check "$root/patches/first-slot.patch" &&
  git apply "$root/patches/first-slot.patch")

# Extract only the required declarations from files with service dependencies.
sed -n '/^pub fn default_weights()/,/^}/p' aeneas/value_model/tests/differential.rs > defaults.rs
sed -n '/^pub const TOP_K_CANDIDATES_TO_SELECT:/p; /^pub const RESULT_SIZE:/p' home-mixer/params/config.rs > limit.rs
{
  echo 'impl CandidateHelpers for PostCandidate {'
  sed -n '/^    fn get_original_tweet_id(.*{$/,/^    }/p' home-mixer/models/candidate.rs
  echo '}'
} > helper.rs
{
  sed -n '/^pub struct SelectResult<C>/,/^}/p' candidate-pipeline/selector.rs
  echo 'pub trait Selector<Q,C> {'
  sed -n '/^    fn select(/,/^    }/p; /^    fn score(/p; /^    fn sort(/,/^    }/p; /^    fn size(/,/^    }/p' candidate-pipeline/selector.rs
  echo '}'
} > selector.rs
{
  sed -n '/^pub struct FilterResult<C>/,/^}/p' candidate-pipeline/filter.rs
  echo 'pub trait Filter<Q,C> {'
  sed -n '/^    fn enable(/,/^    }/p; /^    fn filter(/p' candidate-pipeline/filter.rs
  echo '}'
} > filter.rs
echo "X $x_pin"
echo "x-formalize $xf_pin"
rustc --version
for dep in md5 rustc_hash; do
  rustc --edition 2024 --crate-type=rlib --crate-name "$dep" \
    "aeneas/value_model/stubs/$dep/src/lib.rs" -o "lib$dep.rlib"
done
rustc --edition 2024 -O replay.rs --extern md5=libmd5.rlib --extern rustc_hash=librustc_hash.rlib -o replay
./replay
