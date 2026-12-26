# Prescribed edges at the Fano threshold

[Manuscript](fano.pdf) · [LaTeX](fano.tex)

The paper gives a written proof for all positive ranks in its stated range. The complete layer means that all k-subsets of the same n-set are available. The triple criterion assumes empty common intersection. The construction in Section 4 for ordinary triples needs only the availability of the triple and transversal number at least n−k+1. Here n can be a numerical parameter smaller than the actual ground set size. Both the exceptional construction and the passage from a pair to a triple use the complete layer.

Use Python 3.10 or later with assertions enabled.

~~~sh
python3 threshold.py
python3 fano_exact.py
~~~

The first program checks the examples and small combinatorial counts. The second enumerates omission multisets for one labelled Fano plane in the indicated range through k = 12. It checks all pair and empty-intersection triple profiles up to permutation, conditional on rigidity. At k = 12 and n = 22 it tests 5,216 multisets and finds two exceptional profiles. Neither script is required for the general proof.
