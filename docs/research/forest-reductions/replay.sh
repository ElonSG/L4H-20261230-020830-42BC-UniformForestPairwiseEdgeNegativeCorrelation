#!/bin/sh
set -eu
if [ "$#" -ne 1 ]; then
  printf '%s\n' 'Usage: sh replay.sh /path/to/lean/environment' >&2
  exit 2
fi
sources=$(CDPATH='' cd "$(dirname "$0")" && pwd)
(cd "$sources" && LC_ALL=C shasum -a 256 -c SHA256SUMS)
cd "$1"
work=$(mktemp -d "${TMPDIR:-/tmp}/forest-reductions.XXXXXX")
lake env sh -eu -c '
  sources=$1
  work=$2
  lean --version
  test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
  export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
  for module in Target ForestBridge ForestTwoTerminal ForestWeightTransfer ForestCutGeometry ForestThreeEdgeCut ForestFourEdgeCut ForestFourPortBoundary ForestCompositionBound ForestSmallExterior; do
    lean --trust=0 -j1 -DwarningAsError=true --root="$sources" \
      -o "$work/$module.olean" "$sources/$module.lean"
    leanchecker -v "$module"
  done
' replay "$sources" "$work"
rustc --edition=2021 -D warnings -O "$sources/separator-example.rs" -o "$work/separator-example"
"$work/separator-example"
rustc --edition=2021 -D warnings -O "$sources/subdivision-example.rs" -o "$work/subdivision-example"
"$work/subdivision-example"
