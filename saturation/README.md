# Saturated five-row prefixes and a four-position exclusion

**Partial results on Erdős 644(i) · review draft**

For a k-uniform family with P₇, τ > T and integer T satisfying 3k ≤ 4T < 4k, consider six-row lists of maximum degree at most four, with repetitions allowed. Minimize the number q of degree-four points and then the number e of unordered covering pairs over all ties. Suppose q > 0 and a list attaining both minima has exactly four positions containing degree-four points. Choose either remaining row U. Counting degrees on the four active positions alone, let h be the number of triples and a the number of doubles that belong to U. If d = k−T ≥ 2 and t = T−q < d, then β = 2(h+a)−t−(4T−3k) cannot be zero.

Read [the paper](paper.pdf) for the proof. Sections 2–5 construct the exchange. For each target, one reply serves all four omission identities. Different targets may use different replies. Choose the sixth row after fixing the five-row prefix and its veto. Sections 6–7 give the finite exclusion and a separate asymptotic restriction on small slack. The general positive-slack case remains open here. At level q+1, the minimum e no longer applies.

Fernando Moreno Ruiz directed the project. OpenAI Codex developed the proofs, formalized the auxiliary results in Lean and prepared the manuscript. No human peer review or priority is claimed.

## Checks and boundaries

- Saturation.prefixLoss accepts a finite set of ordered pairs. The application takes one orientation per unordered pair. It takes the two minimum inequalities as inputs and checks the induced-edge comparison, saturation and the one-unit case.
- triangle and capacity check the elementary equations of Section 4. In exclusion, l is λ, r is ρ, b is 4B, m is |M|, f is the rounded product. The inputs include the first inequality of (9) scaled by eight and a rounding lower bound. The contradiction includes d=2. The endpoint lemma proves the last quadratic bound homogeneously with integer inputs. Its real-variable justification by convexity appears in Section 7.
- counts.py enumerates 42 allowed nonempty masks, tests the triple decomposition and classifies 40 covering types for each omission. It checks the degree-two expansions by exact rational interpolation. It does not sample candidate families.
- The classification by actual rows, averaging, choice of vetoes and subsequence argument are in prose. No end-to-end Lean formalization is claimed.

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

On systems with GNU coreutils, `sha256sum -c SHA256SUMS` also works. Look for the following messages. Their order may depend on output buffering.

```text
5 axiom checks passed
Weakened hypothesis rejected by this proof
42 masks, four omissions, 40 covering types each
Both polynomial identities passed
```

The checker compares the Lean output with `axioms.txt`. In a temporary copy it weakens the pair-count hypothesis of `exclusion` from 8f ≤ R to f ≤ R, keeping the right-hand side R and the conclusion unchanged. The proof script should fail under this change. This test does not decide the truth of the altered implication.

## Rebuilding the paper

In the same copy, run `tectonic -C paper.tex` with Tectonic 0.17.0 and a populated TeX cache. The style and bibliography are in `style.tex` and `references.tex`. This replaces `paper.pdf`. Check the distributed file hashes before rebuilding, since PDF metadata may vary.
