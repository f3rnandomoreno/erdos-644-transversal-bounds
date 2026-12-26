# Large traces across a vertex cut under the seven-edge condition

**Fernando Moreno Ruiz · 26 December 2026 · Partial result on [Erdős 644](https://erdosproblemaday.com/problem/644)**

[Paper (PDF)](traces.pdf) · [LaTeX](traces.tex) · [Lean audit](lean/Audit.lean) · [Expected output](lean/checked.txt)

Theorem Z bounds the transversal number of the family of edges leaving a prescribed vertex set X while meeting X in more than a specified number of points. It assumes a prescribed lower bound for the transversal number inside X and the existence of an exterior edge with small trace. The transversal of the exterior family may use vertices anywhere.

The audited theorem `Erdos644.teoremaZ` proves the contrapositive of Theorem 1. Corollaries 3 and 4 are written deductions about cuts and vertex deletion. For example, conditionally on k = 100 and τ ≥ 78 under P₇, every vertex ordering has a prefix with induced transversal number 35. At such a cut the edges with 1 to 84 points outside require at least 43 points to hit them. This is a necessary condition, with no assertion that a family at this threshold exists.

## Reproduction

Run these commands from this directory with Tectonic and elan installed. The manifest pins Mathlib and the toolchain selects Lean 4.36.0.

~~~sh
tectonic traces.tex
cd lean
lake exe cache get
lake build Erdos644
lake env lean Audit.lean > audit.log
grep 'depends on axioms' audit.log | diff -u checked.txt -
~~~

The audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. Formal verification applies to the specified statements. The sources include Spanish comments.

Fernando Moreno Ruiz directed the project. Claude Code and OpenAI Codex agents contributed to the proofs and Lean sources. Codex prepared the article, with a separate AI review. No human peer review or priority claim is implied. Neither general question of Erdős 644 is settled here.
