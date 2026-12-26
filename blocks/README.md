# Transversals from one permitted block profile

**Fernando Moreno Ruiz · 26 December 2026 · Partial result on [Erdős 644](https://erdosproblemaday.com/problem/644)**

[Paper (PDF)](blocks.pdf) · [LaTeX](blocks.tex) · [Lean audit](lean/Audit.lean) · [Expected output](lean/checked.txt)

Suppose a finite k-uniform family has P₇, and membership depends only on the intersection sizes with M blocks of sizes cⱼ. Then

$$
\tau\le\max\left\{\sum_j\lceil c_j/3\rceil,\left\lfloor(3k+M)/4\right\rfloor+1\right\}.
$$

With uniformly sublinear M and at most 9k/4 + o(k) vertices, this gives the limiting extremal coefficient 3/4 for classes containing the complete examples in the paper. We require all realizations of each admitted profile. The profile set itself may have gaps.

The four audited Lean results cover the empty-triple lemma with floor rounding, the three-copy construction with an upper bound on the union, the displayed maximum and the integer alternative. The refinement by the number of odd profile coordinates and the limiting argument are written deductions.

## Reproduction

Run these commands from this directory with Tectonic and elan installed. The manifest pins Mathlib and the toolchain selects Lean 4.36.0.

~~~sh
tectonic blocks.tex
cd lean
lake exe cache get
lake build Erdos644
lake env lean Audit.lean > audit.log
grep 'depends on axioms' audit.log | diff -u checked.txt -
~~~

The audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. Formal verification applies to the specified statements. The sources include Spanish comments.

Fernando Moreno Ruiz directed the project. Claude Code and OpenAI Codex agents contributed to the proofs and Lean sources. Codex prepared the article, with a separate AI review. No human peer review or priority claim is implied. Neither general question of Erdős 644 is settled here.
