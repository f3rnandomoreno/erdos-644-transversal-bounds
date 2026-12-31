#!/bin/sh
# One pinned Mathlib environment for the six Q1 packages.
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
cd ..
for dir in pressure saturation anchors spreading saturation-v2 anchors-v2
do
  (cd "$dir" && sha256sum -c SHA256SUMS)
done
if test -z "${LEAN_PACKAGES:-}"
then
  (cd anchors-v2 && lake exe cache get Mathlib.Data.Finset.Card Mathlib.Data.Finset.Powerset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Fintype.Card Mathlib.Tactic.FinCases Mathlib.Tactic.Linarith Mathlib.Tactic.Ring)
  LEAN_PACKAGES="$PWD/anchors-v2/.lake/packages"
  LEAN_BIN=$(cd anchors-v2 && elan which lean)
fi
test "$(git -C "$LEAN_PACKAGES/mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
LEAN_BIN=${LEAN_BIN:-lean}
"$LEAN_BIN" --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
LEAN_PATH=
for pkg in mathlib batteries aesop Qq proofwidgets LeanSearchClient plausible importGraph
do
  lib="$LEAN_PACKAGES/$pkg/.lake/build/lib/lean"
  test -d "$lib"
  LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$lib"
done
export LEAN_PATH LEAN_BIN
export PYTHONUNBUFFERED=1
tmp=$(mktemp -d)
trap 'rm -f -- "$tmp"/1120.json "$tmp"/2240.json "$tmp"/3360.json "$tmp"/4480.json "$tmp"/11200.json; rmdir "$tmp"' EXIT
(
  cd anchors
  for k in 1120 2240 3360 4480 11200
  do
    python3 -I -B generate.py "$tmp/$k.json" "$k"
    python3 -I -B verify.py "$tmp/$k.json"
  done
  cmp "$tmp/1120.json" witnesses.json
)
(cd saturation-v2 && python3 -I -B examples.py)
(cd anchors-v2 && python3 -I -B check.py)
for dir in pressure saturation spreading saturation-v2 anchors-v2
do
  printf '\nChecking %s\n' "$dir"
  (cd "$dir" && python3 -I -B verify.py)
done
printf '\nAll six Q1 packages passed. The universal coefficient is open.\n'
