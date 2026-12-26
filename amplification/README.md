# Amplification along ordered chains

[PDF](amplification.pdf) · [LaTeX](amplification.tex) · [Finite checks](check.py) · [Lean prefix lemmas](Prefixes.lean)

For fixed r ≥ 3 the normalized maximum transversal number converges for families shifted within at most w ordered chains, with w fixed. Every diverging sublinear chain budget has the same limit, namely the supremum of the fixed-budget limits. Theorem 1 controls the finite loss independently of the size of the ground set. Corollary 4 is conditional for unrestricted families. Proposition 5 concerns a different operation on parity layers.

Use Python 3.10 or later, Tectonic and elan in this directory.

~~~sh
python3 check.py
lean +leanprover/lean4:v4.36.0 Prefixes.lean
tectonic amplification.tex
~~~

The Python checks cover the parity template, all 42 oriented choices of two distinct exceptional positions, prefix rounding in two finite ranges, and rank extension on small shifted families. They require assertions. The proofs for general parameters are in the paper.

The Lean 4.36 file uses Std. Its 15 audited declarations include simultaneous prefix rounding, construction of a single list of labels for all prefixes, row demand conditional on the clone counts, and projection of prefix transversals. Selecting maximal signatures, shifting, retaining the earliest occurrences of each row, preservation of the local property, the convergence argument and the parity example are written arguments outside Lean.
