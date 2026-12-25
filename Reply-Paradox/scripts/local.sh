#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
tc=$(cat lean-toolchain)
lake "+$tc" build
lake "+$tc" env lean scripts/Audit.lean
