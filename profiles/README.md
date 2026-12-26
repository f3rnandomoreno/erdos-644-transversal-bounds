# Integer bounds for local transversals in block families

[Manuscript](profiles.pdf) · [LaTeX](profiles.tex) · [Finite checks](check.py)

For a finite family containing every realization of each allowed profile of sum k, assume that at most two points can hit every list of seven edges, with the points chosen separately for each list. The transversal number is at most ⌊(3k+5)/4⌋ under any one of the following hypotheses.

- There are at most two blocks, of arbitrary sizes.
- There are three blocks and one has size c and maximum occupancy b satisfying 2⌈4b/3⌉ ≤ 3(c−b).
- All blocks have size at least k, with no restriction on their number.

The maximum over the first class equals this bound for k ≥ 9. The proof of attainment uses [Lemma 2 of the companion manuscript](../fano/fano.pdf). The upper bounds are self-contained. The third hypothesis does not cover the parity example when k is divisible by four. The unrestricted problem remains open in this work.

## Reproduction

Run in this directory with Tectonic and Python 3.10 or later.

```sh
tectonic profiles.tex
python3 -B check.py
```

The Python program uses only the standard library. Run with assertions enabled. It tests rounding, the cyclic and reserve constructions, and the arithmetic for attainment. For every nonempty two-block profile family with 1 ≤ k ≤ 9 and 0 ≤ n₁ ≤ n₂ ≤ 2k it computes the transversal number using the largest independent set. For those exceeding the proposed upper bound it constructs seven rows and checks that every pair of vertices misses a common row.

Expected output

```text
group sizes, p<=500 and 0<=k-p<=5 7493
three high classes, k<=15 {'322': 153906, '331': 1914}
two classes, k<=9, 0<=n<=m<=2k {'all': 113213, 'above': 88308, 'fano': 88276, 'reserve': 32}
reserve parameters, k<=50 28425
optional block, c<=100 1354746
attainment arithmetic, 9<=k<=1000 992
```

These finite checks supplement the written proof. No priority claim or human peer review is implied. The manuscript credits earlier work and describes the use of AI.
