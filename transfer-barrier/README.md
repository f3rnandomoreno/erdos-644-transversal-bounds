# Support transfer and a lower bound on joint costs

Fernando Moreno Ruiz · 1 January 2027 · Partial results on [Erdős 644(i)](https://www.erdosproblems.com/644)

[Article](paper.pdf) · [Source](paper.tex) · [Lean verifier](verify.py) · [Checksums](SHA256SUMS)

## What the obstruction says

Let H be a finite family of k-sets, k positive, in which any at most seven rows admit a hitting pair. Suppose τ(H) > T with 3k ≤ 4T and T ≤ k. Give the points nonnegative rational weights covering each row to weight at least one, of total at most 2+δ with δ ≥ 0. Take the T−⌈k/2⌉ heaviest points. Choose any six rows avoiding those points with every degree at most four, and let U be their positive-weight degree-four points. Compare with any six lists of six rows in H, each list of maximum degree at most four. Repetitions are allowed.

Count C points in U of degree three in every comparison. Count P by charging each degree-four point in each comparison once, twice if in U. Then

**3k ≤ 1432(C+P) + 4608kδ + 576.**

This lower bound complements the [earlier upper estimate for T](../joint-contacts). It rules out sublinear C+P with δ=o(1) on any sequence satisfying the hypotheses. It neither constructs a counterexample nor settles the universal three-quarter bound.

## A separate reduction

If a subfamily K resists all vetoes of size at most t and R is any six-row list of maximum degree four in H with q degree-four points, then for every Y some F in K satisfies

**72|F ∖ Y| ≥ 36t − 15|Y| − q − 42.**

For 1 ≤ t ≤ k, any rational fractional cover of K of total weight 1+u ≤ 2 satisfies **72t ≤ (87k − 21t + q + 42)u**. These estimates do not use C, P or a cheap cover of H. See [EscapeLaw](EscapeLaw.lean) and Sections 2–3. Deriving a conflicting upper bound on growth in the general case remains open.

## Reproduction

In a full checkout, with Lean 4.36.0, leanchecker and Python 3.10 or later, run from this directory

```sh
sha256sum --check SHA256SUMS
lake exe cache get
lake env python3 -I -B verify.py
```

With the pinned mathlib and its dependencies already on LEAN_PATH, run `python3 -I -B verify.py` directly. The script checks hashes of 119 shared sources and compiles 126 modules in a fresh directory. It checks 348 dependency reports, including [11 local reports](axioms.txt), then replays the seven local modules. Only propext, Classical.choice and Quot.sound are allowed. Three proof mutations must fail with the specified diagnostics. The test replacing +12 by +0 is intentional. The support inequality even permits +7, so a change to +11 would still be provable. The tests do not certify optimality.

To recreate the six-page PDF, run `pdflatex -no-shell-escape -halt-on-error paper.tex` twice with TeX Live. The paper identifies the formal and informal steps, including the asymptotic deductions.

Fernando Moreno Ruiz directed the research. OpenAI Codex developed, formalized and checked the arguments and prepared the article. Native GPT-6 Luna agents explored alternatives and separately reviewed the obstruction. Claude Opus 5.5 assisted earlier anchor work. Section 6 credits prior work including Plasma AI. No independent human certification or absolute priority is claimed.
