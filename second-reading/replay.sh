#!/bin/sh
# Use the project and revision pinned in cores-lean.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
repo=$(dirname "$here")
project=$(CDPATH= cd -- "${LEAN_PROJECT:-$repo/cores-lean}" && pwd)
py=$(command -v "${PYTHON:-python3}")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$repo"
shasum -a 256 -c second-reading/SHA256SUMS
(cd cosets && shasum -a 256 -c SHA256SUMS)
(cd selection && shasum -a 256 -c SHA256SUMS)
cmp cores-lean/lean-toolchain "$project/lean-toolchain"
cmp cores-lean/lake-manifest.json "$project/lake-manifest.json"
cd "$project"
lake env lean --version
lake env lean "$here/Finish.lean" > "$tmp/finish"
diff -u "$here/finish.txt" "$tmp/finish"
lake env lean "$here/Parity.lean" > "$tmp/parity"
diff -u "$here/parity.txt" "$tmp/parity"
echo '10 + 11 axiom reports match.'
cd "$repo"
"$py" -I -B fano/threshold.py
"$py" -I -B fano/fano_exact.py
"$py" -I -B checks/colours.py
echo 'Second-reading checks completed.'
