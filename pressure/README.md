# Six positions and pressure on four rows

**Partial results on Erdős 644(i) · review draft**

Read [the paper](paper.pdf) for the argument. For a k-uniform family with τ > T and 3k ≤ 4T ≤ 4k, minimize the number q of degree-four points over six-row lists of maximum degree at most four. The union of these points and the live degree-two points has size at most 3(k−T).

For q > 0 put λ = 4T−3k and ρ = 3(k−T)−q. Every minimum has at least k+λ+ρ/3 degree-three points. Some minimum preserving the same degree-four set and active positions has at least k+λ+ρ/2. For four arbitrary rows the union has size at most k+T+3ρ/2 if the common intersection has size q, and at most k+T+ρ if it has size less than q.

Only the reduction to live traces requires P₇. The counts include degree-three points without a partner. Finding one set that hits all remaining traces within budget is still open here. These results give no new universal coefficient.

## Lean map

Pressure.lean is a standalone consolidation with the original mathematical identifiers. Cobertura.Resiste H (T+1) expresses resistance through T. Seis.Minima uses six ordered slots, repetitions allowed, and minimizes just the quadruple count. Seis.existe, Seis.cota and Pressure.every give existence, the charge, and the residual result for each minimum with union cost. Ocho.unidades counts missing triples. Inactivas.mejoraTotal gives both parts of (2) as 9T ≤ 3k+q+3|D| and 5T ≤ k+q+2|D'|. Transferencia.universal and Pressure.unionBound cover the equal-core case, NucleoMenor.amplitud the smaller core. The project comparison, interpretations and equivalences of notation are written deductions.

## Reproducing the certificate

Run the following commands in a clean copy of this directory. You need a POSIX shell, Python 3.10 or later, Git, and Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). Use a prebuilt Lake environment with Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies. Set `LEAN_PACKAGES` to the absolute path of the project's `.lake/packages` directory containing the eight package directories listed below. Set `LEAN_BIN` to the absolute path of the Lean executable.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
: "${LEAN_PACKAGES:?Set LEAN_PACKAGES}" "${LEAN_BIN:?Set LEAN_BIN}"
test "$(git -C "$LEAN_PACKAGES/mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
"$LEAN_BIN" --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
LEAN_PATH=
for pkg in mathlib batteries aesop Qq proofwidgets LeanSearchClient plausible importGraph
do
  lib="$LEAN_PACKAGES/$pkg/.lake/build/lib/lean"
  test -d "$lib"
  LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$lib"
done
export LEAN_PATH LEAN_BIN
python3 -I -B verify.py
```

On systems with GNU coreutils, `sha256sum -c SHA256SUMS` also works. The expected output ends with

```text
30 axiom checks passed
Altered conclusion rejected
```

The checker compares the Lean output with `axioms.txt` and then changes the coefficient of T from 7 to 8 in the final conclusion. The original proof script should fail on that change. Whether the stronger statement holds is a separate question.

## Rebuilding the paper

In the same copy, run `tectonic -C paper.tex` with Tectonic 0.17.0 and a populated TeX cache. The style and bibliography are in `style.tex` and `references.tex`. This replaces `paper.pdf`. Check the distributed file hashes before rebuilding, since PDF metadata may vary.
