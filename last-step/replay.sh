#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
repo=$(dirname "$here")
project=$(CDPATH= cd -- "${LEAN_PROJECT:-$repo/cores-lean}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$repo"
shasum -a 256 -c last-step/SHA256SUMS
cmp cores-lean/lean-toolchain "$project/lean-toolchain"
cmp cores-lean/lake-manifest.json "$project/lake-manifest.json"
cd "$project"
lake env lean --version
lake env lean "$here/LastStep.lean" > "$tmp/report"
diff -u "$here/checked.txt" "$tmp/report"
echo '13 axiom reports match.'
