# Seven-edge transversals for paired binary labels

[PDF](paired.pdf) · [LaTeX](paired.tex) · [Mask checks](check.py) · [Lean arithmetic](Budget.lean)

For the full k-uniform family with a prescribed binary sum, assume that equal labels occur in pairs, 8n ≤ 17k, and every seven or fewer edges admit a transversal of at most two points. The paper proves 4τ ≤ 3k + 34 with no restriction on the dimension of the labels. Arbitrary subfamilies need not contain the seven constructed sets.

Run from this directory with Python 3.10 or later, Tectonic and elan.

~~~sh
python3 check.py
lean +leanprover/lean4:v4.36.0 Budget.lean
tectonic paired.tex
~~~

Python checks the seven Fano lines, the rank-eight pattern, all 16 independent activation counts in the rank-sixteen pattern and the eight residual rows. Run with assertions enabled. Lean uses Std only. Its nine audited declarations cover the numerical deductions from the two edge counts, the separate lists of active slots, the rank and the total point budget. The paper proves the existence of the two disjoint index sets and explains the assignment of the actual pairs, the vector sums and the contradiction with the local condition. These combinatorial steps are outside the Lean file.
