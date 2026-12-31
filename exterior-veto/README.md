# Exterior points after a veto

**Fernando Moreno Ruiz · 31 December 2026 · Partial results on [Erdős 644(i)](https://www.erdosproblems.com/644)**

[Article](paper.pdf) · [LaTeX](paper.tex) · [First bounds](ExteriorFinal.lean) · [Projected replies](ProjectionGrowth.lean) · [Support](ProjectionIteration.lean) · [Replay](verify.py) · [Finite checks](arithmetic.py)

## Main results

Every row has size k ≥ 1 and any seven or fewer rows have a two-point transversal. For an integer T, assume every veto of T or fewer points has a disjoint row. Set d = k − T, λ = 4T − 3k ≥ 2 and η = k mod 2. The ground type and the family may be infinite.

* **Exterior after a prescribed veto.** Take any Y of size at most k + T + c, c ≥ 0, and any Z of size at most d. Write z = |Z ∖ Y|. A single disjoint reply G, of width w = |G ∖ Y|, satisfies
  **2λ + 2·1{w > 0} ≤ 3(c + z) + min(|A ∖ (Y ∖ Z)|, w) + 8w**
  simultaneously for every row A. In particular 9w ≥ 2λ − 3(c + z). Only vetoes outside Y contribute to this last price.
* **Every prescribed distant pair.** Fix A,B with |A ∩ B| ≤ d. Some C,D have A ∩ B ∩ D empty, 6T ≤ k + 2|A ∪ B ∪ C| + η, and **29T + 2 ≤ 6k + 9|A ∪ B ∪ D ∪ C| + 3η**. C may intersect A ∩ B. Each row has a distant partner.
* **A condition on counterexamples.** If Δ = 2λ − 3c > 0 and 6T ≤ 5k + 2, rows with at least Δ/18 points outside Y have transversal number exceeding floor(Δ/6). When Y contains a row the threshold can be increased to Δ/16. An upper bound on this transversal number for some suitable Y is still needed. The results include q = 0 and do not prove the conjecture.

* **Near the threshold.** Write C = c + z and v = |Z|. If C < λ, v + 2C ≤ d and 4v + 31C + 9λ ≤ 2k, some reply G disjoint from Z satisfies **4|G ∖ Y| + C ≥ λ + 1**. Thus when 8λ + 12c ≤ k and c < λ, rows with more than r = floor((λ − c)/5) exterior points resist every veto of size r. For each fixed ε > 0 below 3/124, T/k → 3/4 + ε and c = o(k) give resistance at least (4ε/3 − o(1))k at exterior width (2ε/3 − o(1))k.
* **Successive choices.** When |Y| ≥ k + T the positive part of k + T + λ − |Y| decreases by a factor at most 3/4 on adjoining an appropriate row, even against an internal veto with v + 2λ ≤ d + 2 and 4v + 40λ ≤ 2k + 31. Section 14 gives a simultaneous lower bound on the fourth-row union and a bound for five rows that preserves the empty triple.
* **Support.** For a support of size N with 32N ≤ 58k + 9, we get **5T ≤ 2k + N**. A version for the rows surviving a prescribed veto gives 5T ≤ 38m in every P₇ subfamily of the rank-10m fixed-pair example of Plasma AI. In particular at m = 3n, τ ≥ 23n is ruled out for n ≥ 6, even if neither reference row is present.

## Checking the arguments

The first nine entries use namespace `ExteriorPressure` unless another is named. The last entries use `ExteriorReview` and `ExteriorGrowth`. No additional projection hypothesis is needed in Theorems 6–8. The older intermediate arguments are included so that the improvements can be checked separately.

| Article or comparison | Source and declaration |
|---|---|
| Sections 1 and 5, one reply for all anchors | [ExteriorFinal](ExteriorFinal.lean), `robust`, `resistant`, `toll_full` |
| Lemma 3, lift a pair of shortened traces | [ExteriorTrace](ExteriorTrace.lean), `project`, `lift_gap` and [ExteriorMixed](ExteriorMixed.lean), `strict_lift` |
| Lemma 4, strict endpoint with positive loss | [ExteriorMixed](ExteriorMixed.lean), `mixed`, using [ExteriorTest](ExteriorTest.lean), `fill`, `one`, `two` |
| Lemma 5, widen the forbidden interval and veto the common part | [SharedTrace](SharedTrace.lean), `SharedTrace.interval` and [SharedBudget](SharedBudget.lean), `SharedTrace.price` |
| Section 5, resistant subfamilies with large exterior | [ExteriorCounter](ExteriorCounter.lean), `counterexample`, `anchored_counterexample` |
| Section 6, prescribed pair | [ExteriorFinal](ExteriorFinal.lean), `quartet`, `positive_minimum`. The third row is obtained by `SharpPair.wide` in the companion centred-replies package. |
| Section 7, prescribed halves and three replies avoiding one veto | [ExteriorSplit](ExteriorSplit.lean), `split`, `empty_triple`. The three rows avoid the veto and have empty common intersection. |
| Section 8, optional intersection transfer | [ExteriorMiddle](ExteriorMiddle.lean), `middle`, `transfer`. The latter explicitly assumes the required projected pair criterion. |
| Section 9, any subfamily of the fixed-pair model | [ExteriorModel](ExteriorModel.lean), `reference_bound`, `no_reference` and [ExteriorFinal](ExteriorFinal.lean), `at_thirty` |
| Sections 10–11, prescribed intersection from López Sanz and OpenAI Codex | [ProjectionProof](ProjectionProof.lean), `ExteriorReview.prescribedPair` using [ProjectionDensity](ProjectionDensity.lean), [ProjectionShatter](ProjectionShatter.lean) and their imports |
| Sections 11–12, integer range and excluded endpoint | [ProjectionRange](ProjectionRange.lean), [ProjectionParameters](ProjectionParameters.lean), [ProjectionLift](ProjectionLift.lean), [ProjectionCost](ProjectionCost.lean) |
| Theorem 6 and Section 13 | [ProjectionGrowth](ProjectionGrowth.lean), `escaping`, `resistance_range`, `internal`, `equal_threshold`, `third_threshold`, `step` and [ProjectionIteration](ProjectionIteration.lean), `grow` |
| Theorem 7 and Section 14 | [ProjectionQuartet](ProjectionQuartet.lean), `priced` and `five` |
| Theorem 8 and Section 15 | [ProjectionIteration](ProjectionIteration.lean), `adjusted_budget`, `finite_support` and `pair_support` |

### Earlier estimates and attribution

* [ExteriorScale](ExteriorScale.lean), [ExteriorReader](ExteriorReader.lean) and [ExteriorVeto](ExteriorVeto.lean) record the initial budget calculation and the threshold at rank 30n. [ExteriorCut](ExteriorCut.lean), [ExteriorWitness](ExteriorWitness.lean) and [ExteriorExample](ExteriorExample.lean) improve the width by truncating the two traces to different lengths. Their restriction 2|Z| + z + c ≤ 2d + 2 still includes a few cases at |Z| = d + 1. The final statement `robust` works throughout |Z| ≤ d for all c,z and gains two integer units for positive width.
* [SharedQuartet](SharedQuartet.lean), `SharedTrace.quartet` gives 29T ≤ 6k + 9u + 3. The final proof in [ExteriorFinal](ExteriorFinal.lean) improves the right-hand additive constant from 3 to 1 in odd rank and to −2 in even rank. The coefficient is unchanged. The reviewing agent’s three Shared modules are preserved unmodified.
* For the maximum N of empty-triple four-row unions through a specified first row, [ExteriorFour](ExteriorFour.lean), `four`, proves 23(N − k − T) ≥ 12λ + 10 when 119T + 18 ≤ 95k. Its optional `four_projection` gives 32(N − k − T) ≥ 17λ + 13 when 24T + 12 ≤ 19k **under the explicit projection input** of López Sanz and OpenAI Codex. That input is now proved in this package. Both remain intermediate results. The prescribed-pair estimate gives 9(N − k − T) ≥ 5λ + 2 − 3η without either extra range restriction or projection. Only λ = 5,7,9,11 can favour either earlier scalar bound by one in its range. For λ ≥ 22 the real comparison already suffices and the smaller cases are finite.
* The erdos644 project already supplied the support slope 3/11 in the range N ≤ 2k. Plasma AI supplied the fixed-pair relaxation and the earlier low-degree estimates. Sections 8 and 9 separate those precedents from the statements here. There is no claim of absolute priority or independent human review.

## Reproduction

Use Lean 4.36.0 (revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), its matching `leanchecker`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and Python 3. The manifest records the pinned packages. The shared source root must contain `pressure`, `spreading`, `confinement`, `centered-replies` and `two-positions`. For a fresh checkout, use the manifest from this directory, fetch the pinned packages with Lake and obtain the Mathlib cache. The imported modules include `Mathlib.Combinatorics.SetFamily.Shatter`, which is needed for the projection argument. In a prepared checkout with the pinned Mathlib built, run

```sh
sha256sum --check SHA256SUMS
python3 -I -B arithmetic.py
lake env python3 -I -B verify.py /path/to/erdos-644-transversal-bounds
```

With a prebuilt matching Lean environment already on PATH and LEAN_PATH, the last command can be run directly as `python3 -I -B verify.py /path/to/erdos-644-transversal-bounds`. The optional argument defaults to the parent directory. The script checks source fingerprints for 17 shared modules, rebuilds them and all 34 local modules in a temporary directory, treats warnings as errors, checks the 96 local dependency reports in [axioms.txt](axioms.txt), and runs `leanchecker` on each local module. The only allowed dependencies reported are propext, Classical.choice and Quot.sound. The shared Moves module is a definition and has no proof reports. Twenty-six mutations check that altered proofs fail. Their rejection does not establish that the altered numerical statements are false.

The independent arithmetic script tests the two trace arguments, compares the rounded quartet bounds, and checks the six-veto construction for 2,000 scales. It tests all qualifying uniform families on at most six points in positive layers with at most 15 members when the projection criterion requires a proper intersection. It also checks the endpoint, the iteration and the fourth- and fifth-row inequalities. It does not assume that a family realizes a tested tuple. The final output of each script should report that all checks passed.

For the article, run `pdflatex -no-shell-escape -halt-on-error paper.tex` twice on a standard TeX Live installation.

## Credits

Fernando Moreno Ruiz directed the project. OpenAI Codex and its native agents developed, formalized and checked the arguments. The exterior agent established the two budgets, the unequal trace lengths, the strict endpoint for positive loss and the parity improvement. The reviewing agent established the wider interval, the common veto and the original prescribed-pair inequality. Another native reviewer derived the projection range and support refinement. The coordinating agent formalized the projection lemma, using the Mathlib proof of Sauer–Shelah, and proved the iteration and the joint fourth-row and fifth-row estimates. The original prescribed-intersection argument is due to [L. López Sanz and OpenAI Codex](https://github.com/llopez-s/erdos-644-adaptive/blob/7d6fbd8122009cc50d1ac05be72ea4edf771a2f8/projection/paper.tex). Claude Code agents using Claude Opus 5.5 contributed to the earlier almost-core strategy and the earlier work on small supports, as recorded in the article.
