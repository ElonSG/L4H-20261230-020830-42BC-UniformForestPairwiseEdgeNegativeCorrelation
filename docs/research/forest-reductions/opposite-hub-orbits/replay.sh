#!/bin/sh
set -eu
if [ "$#" -ne 2 ]; then
  printf '%s\n' 'usage: sh replay.sh PINNED_LAKE_ENV FRESH_WORK_DIR' >&2
  exit 2
fi
export LC_ALL=C LC_CTYPE=C LANG=C
bundle=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
environment=$(CDPATH= cd -- "$1" && pwd)
[ "$(cat "$environment/lean-toolchain")" = leanprover/lean4:v4.35.0 ]
[ "$(git -C "$environment/.lake/packages/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679 ]
(cd "$bundle" && shasum -a 256 -c SHA256SUMS)
mkdir -- "$2"
build=$(CDPATH= cd -- "$2" && pwd)
cp "$bundle/../mirrored-midpoint/ForestMirroredMidpoint.lean" \
  "$bundle/ForestOppositeOrbit.lean" "$bundle/orbit-charts.rs" \
  "$bundle/reversed-light.rs" "$build/"
cd "$environment"
lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in ForestMirroredMidpoint ForestOppositeOrbit; do
    lean --trust=0 -j1 -DwarningAsError=true --root="$1" \
      -o "$1/$module.olean" "$1/$module.lean"
    leanchecker "$module"
  done
' sh "$build"
rustc --edition=2021 -D warnings -C overflow-checks=yes -O \
  "$build/orbit-charts.rs" -o "$build/orbit-charts"
"$build/orbit-charts"
