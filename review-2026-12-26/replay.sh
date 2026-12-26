#!/bin/sh
# Run from any directory. Requires the packages listed in README.md.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
repo=$(dirname "$here")
project=$(CDPATH= cd -- "${LEAN_PROJECT:-$repo/cores-lean}" && pwd)
py=$(command -v "${PYTHON:-python3}")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"
shasum -a 256 -c SHA256SUMS
for dir in selection scores cosets; do
  (cd "$repo/$dir" && shasum -a 256 -c SHA256SUMS)
done
for dir in "$repo/cores-lean" "$repo/selection/lean"; do
  cmp "$project/lean-toolchain" "$dir/lean-toolchain"
  cmp "$project/lake-manifest.json" "$dir/lake-manifest.json"
done
cd "$project"
lake env lean --version
lake env lean "$here/cosets/Loads.lean" > "$work/loads"
diff -u "$here/cosets/checked.txt" "$work/loads"
lake env lean "$here/scores/Rounding.lean" > "$work/rounding"
diff -u "$here/scores/checked.txt" "$work/rounding"
lake env "$py" -B "$repo/selection/lean/verify.py" --in-env > "$work/selection"
diff -u "$repo/selection/lean/verified.txt" "$work/selection"
echo 'Lean output matches for loads (18), rounding (4) and selection (54).'
cd "$repo"
"$py" -I -B incidences.py
"$py" -I -B certificates.py
"$py" -I -B arithmetic.py
"$py" -I -B checks/colours.py
"$py" -I -B "$here/refined/joint.py"
if [ "${1:-}" = "--full" ]; then
  (cd cosets && "$py" -I -B teorema_l_checks_v4.py --full)
fi
echo 'Replay completed.'
