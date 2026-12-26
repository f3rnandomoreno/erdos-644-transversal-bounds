# Two replies after dropping one of six edges

**Fernando Moreno Ruiz · 26 December 2026 · Partial result on [Erdős 644](https://erdosproblemaday.com/problem/644)**

[Paper (PDF)](six.pdf) · [LaTeX](six.tex) · [Lean audit](lean/Audit.lean) · [Expected output](lean/checked.txt)

Assume every subfamily of at most seven edges has a transversal of at most two points. On any six positions of maximum vertex degree three, drop one position and retain vertices in pairs covering all five remaining positions. If A and C count retained vertices of residual degrees three and two, respectively, then τ ≤ A + ⌈C/2⌉. We do not prove the existence of this six-tuple under the conjectured linear margin.

The nine audited declarations cover the complementary triples, the two bounds in Theorem 1 and the counting estimates including parity. The consequence with ε and the strict improvement in Proposition 3 are written deductions. [The Python check](example.py) enumerates all covering pairs for 16 examples and all 96 deletions.

## Reproduction

Run these commands from this directory with Tectonic and elan installed. The manifest pins Mathlib and the toolchain selects Lean 4.36.0.

~~~sh
tectonic six.tex
python3 -I -B example.py
cd lean
lake exe cache get
lake build Erdos644
lake env lean Audit.lean > audit.log
grep 'depends on axioms' audit.log | diff -u checked.txt -
~~~

The audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. Formal verification applies to the specified statements. The sources include Spanish comments.

Fernando Moreno Ruiz directed the project. Claude Code and OpenAI Codex agents contributed to the proofs and Lean sources. Codex prepared the article, with a separate AI review. No human peer review or priority claim is implied. Neither general question of Erdős 644 is settled here.
