# Critical families and exchanges with a prescribed point

**Fernando Moreno Ruiz · 26 December 2026 · Partial result on [Erdős 644](https://erdosproblemaday.com/problem/644)**

[Article](critical.pdf) · [LaTeX](critical.tex) · [Combined theorem](lean/Erdos644/Combined.lean) · [Audit](lean/Audit.lean) · [Expected output](lean/checked.txt)

For a finite k-uniform family with the seven-edge property and transversal number t satisfying 4t ≥ 3k + 16, one may retain t and reduce to a critical family with incomparable vertex incidence sets. The new uniform edge size q is at most k. Completion can change the family, so we prescribe the first edge only after reduction.

With 4t ≥ 3k + 68, take any edge of the reduced family. A single witness of size t − 1 works for every choice of a first point on that edge. For each such choice there is a family of reachable replies of transversal number at least b = ⌊(4t − 3q − 40)/28⌋. Each reply contains at least b + 1 points outside the witness and first edge together. Targets and trajectories may vary among replies.

## What Lean checks

| Result | Declaration under Erdos644 |
|---|---|
| Theorem 1 and Corollary 2 | `canonico_reducido`, `Q1_iff_canonica` |
| Fano cut and Lemma 3 | `Corte.corte`, `Corte.fuerza` |
| Directed paths and Theorem 4 | `Alcanzables.dirigido`, `Alcanzables.intercambio_P7` |
| Equal parameters and Corollary 5 | `Alcanzables.escala`, `critical_scale` |

The exchange theorem records a common set D with the size bounds and a family of replies. Its proof obtains D from the cut lemma. The fact that the same D meets all close edges is explicit in the proof and in the lemma. The final estimate in terms of ε is a written consequence.

## Reproduction

Run from this directory with Tectonic and elan installed. The attached project requires Lean 4.36.0 and pins Mathlib and its dependencies. The first run may need network access for these packages.

~~~sh
shasum -a 256 -c SHA256SUMS
tectonic critical.tex
cd lean
lake exe cache get
lake build Erdos644
lake env lean Audit.lean > audit.log
grep 'depends on axioms' audit.log | diff -u checked.txt -
~~~

All eight audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. The current package may emit import-style and deprecation warnings. Neither general question of Erdős 644 is resolved.

Fernando Moreno Ruiz directed the project. Claude Code and OpenAI Codex agents contributed to the proofs and Lean sources. Codex prepared this article. We claim neither priority nor human peer review.
