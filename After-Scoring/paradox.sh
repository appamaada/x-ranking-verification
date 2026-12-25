#!/bin/sh
# Follow the README's three-tweet example through X's scoring, sorting and filters.
# Usage: sh After-Scoring/paradox.sh /path/to/x-algorithm
# Needs Git, tar and Rust with edition 2024. Leaves the checkout unchanged.
set -eu
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
x=${1:?Give the path to a checkout of xai-org/x-algorithm}
x=$(CDPATH= cd -- "$x" && pwd)
pin=303c941ad2758d42e51c1224782d25782e9dcdb6
git -C "$x" cat-file -e "$pin^{commit}" 2>/dev/null || {
  echo "Run git -C $x fetch origin $pin first" >&2; exit 1
}
stage=$(mktemp -d "${TMPDIR:-/tmp}/paradox.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
git -C "$x" archive --output="$stage/x.tar" "$pin" xai-value-model \
  home-mixer/filters/dedup_conversation_filter.rs \
  home-mixer/filters/vf_filter.rs home-mixer/filters/ancillary_vf_filter.rs \
  home-mixer/filters/ancestor_video_filter.rs home-mixer/models/candidate.rs \
  home-mixer/selectors/top_k_score_selector.rs home-mixer/params/config.rs \
  candidate-pipeline/selector.rs candidate-pipeline/filter.rs
cd "$stage"
tar -xf x.tar
mkdir -p proposed/xai-value-model
cp xai-value-model/scoring.rs xai-value-model/weights.rs proposed/xai-value-model/
(cd proposed && git apply --include="xai-value-model/*" "$root/../Pull-Request/exempt-best-post.patch")
# Both copies use this struct. The extra flag defaults to false.
cp proposed/xai-value-model/weights.rs xai-value-model/

# Reuse the stand-ins from replay.rs. Take only the needed declarations from X's
# files with service dependencies.
sed '/^use selector::Selector;/q' "$root/replay.rs" > paradox.rs
cat "$root/paradox.rs" >> paradox.rs
: > defaults.rs
sed -n '/^pub const TOP_K_CANDIDATES_TO_SELECT:/p' home-mixer/params/config.rs > limit.rs
{
  echo 'impl CandidateHelpers for PostCandidate {'
  sed -n '/^    fn get_original_tweet_id(.*{$/,/^    }/p' home-mixer/models/candidate.rs
  echo '}'
} > helper.rs
for part in selector filter; do
  sed -n '/^pub trait /,/^}/p' "candidate-pipeline/$part.rs" > trait.rs
  case $part in selector) name=Selector result=SelectResult;; filter) name=Filter result=FilterResult;; esac
  {
    sed -n "/^pub struct $result<C>/,/^}/p" "candidate-pipeline/$part.rs"
    echo "pub trait $name<Q,C> {"
    sed -n '/^    fn enable(/,/^    }/p; /^    fn select(/,/^    }/p; /^    fn sort(/,/^    }/p
      /^    fn size(/,/^    }/p; /^    fn score(.*;$/p; /^    fn filter(.*;$/p' trait.rs
    echo '}'
  } > "$part.rs"
done
# Stand-ins for two dependencies. X uses md5 only to perturb weights, which is off.
echo 'pub type FxHashMap<K, V> = std::collections::HashMap<K, V>;' > rustc_hash.rs
echo 'pub fn compute<T: AsRef<[u8]>>(_: T) -> [u8; 16] { unreachable!() }' > md5.rs
for dep in rustc_hash md5; do
  rustc --edition 2024 --crate-type=rlib --crate-name "$dep" "$dep.rs" -o "lib$dep.rlib"
done
rustc --edition 2024 -O -A unused paradox.rs --extern rustc_hash=librustc_hash.rlib \
  --extern md5=libmd5.rlib -o paradox
./paradox > actual
cat actual
cmp "$root/paradox.txt" actual
echo 'Every place and score matches paradox.txt.'
