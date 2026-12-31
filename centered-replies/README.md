# Centred replies in the seven-edge problem

**Fernando Moreno Ruiz · 31 December 2026 · Partial results on [Erdős 644(i)](https://www.erdosproblems.com/644)**

[Article](paper.pdf) · [LaTeX](paper.tex) · [Centred estimate](SharpCore.lean) · [Positive minima](SharpSlope.lean) · [Weights](ChordBound.lean) · [Replay](verify.py)

Suppose H is nonempty and k-uniform, k ≥ 1. Every list of at most seven rows admits a two-point cover. Lists allow repetitions, and degree counts positions. An integer 0 ≤ T < τ means that any veto of at most T points has a disjoint reply. Write d = k − T. The results on unions and six positions assume 3k ≤ 4T. The others require no such restriction.

## What this rules out

* **Six-row minima.** Let q minimize the number of degree-four points over six-lists of maximum degree at most four. If q > 0 and 5T ≤ 4k + 2, then **7T + q ≤ 6k + 1**. If 6T ≤ 5k + 1, then **66T + 10q ≤ 57k + 9**. The additive constants 1 and 9 are both attained in the same complete family. This leaves the optimal slopes undetermined.
* **Extension toward 5/6.** If q > 0 and 6T ≤ 5k + 1, then **7T + q ≤ 6k + 1 or 82T + 14q ≤ 71k + 11**. The first holds whenever 16T ≤ 13k + 16 in this range. At T/k = 5/6 the new disjunction restricts q/k to at most 4/21 + O(1/k).
* **A prescribed pair.** Fix A,B with |A ∩ B| ≤ d, and t = d − |A ∩ B|. Some third row gives a union of size at least (6T − k − 1)/2. Another choice gives a union of size at least (7T + t − 2)/3 and empty triple intersection. Both results include q = 0. For q > 0 and 6T ≤ 5k + 1 we also obtain 38T + 6q + 2t ≤ 33k + 7.
* **A set containing one row.** If |Y| = k + T + c, c ≥ 0, and every row has at most w points outside Y, then **8T ≤ 6k + 4c + 5w + 2** provided Y contains some row. At T = τ − 1 this gives an exterior coefficient of 5/8. This improves the coefficient 2/3 in [L. López Sanz and OpenAI Codex](https://github.com/llopez-s/erdos-644-adaptive/tree/7d6fbd8122009cc50d1ac05be72ea4edf771a2f8/reallocation) for c = 0 in the indicated setting.
* **Fractional covers, finite ground set.** For any fractional transversal of weight 1 + v ≤ 2 we have (4v + 2)T ≤ (5k + 1)v for v ≤ 4/5 and 13T ≤ (6 + 5v)k + 2 for v ≥ 4/5. For sequences with k tending to infinity and liminf τ/k ≥ y, 3/4 ≤ y ≤ 11/13, the fractional transversal number has lower limit at least 1 + min{2y/(5 − 4y), (13y − 6)/5}. At y = 5/6 this gives **59/30**.

If a fixed positive excess above 3/4 were possible, large six-row minima and sufficiently cheap fractional covers would both be excluded. These necessary conditions leave smaller positive minima and the case q = 0 with more expensive covers. No proof of the universal coefficient 3/4 is claimed.

## Reading the verification

| Claim | Files and declarations |
|---|---|
| Theorem 1 | [SharpSlope](SharpSlope.lean), `seven` and `fixed`. [SmallMinimum](SmallMinimum.lean), `main`. |
| Theorem 6 | [ShiftedChoice](ShiftedChoice.lean), [ShiftedPrice](ShiftedPrice.lean), [TwinPrice](TwinPrice.lean), `main` and `seven`. |
| Sharp additive constants | [RankFamily](RankFamily.lean), `both`, checks P₇, exact τ and both equalities in one theorem, using [RankSharp](RankSharp.lean). |
| Theorem 2 | [SharpPair](SharpPair.lean), `wide`, and [PrescribedStar](PrescribedStar.lean), `pair`. |
| Theorem 3 and Lemma 5 | [AnchorCost](AnchorCost.lean), `bound`, and [SharpCore](SharpCore.lean), `exclude`. |
| Theorem 4 | [ChordBound](ChordBound.lean), `branches`, [ChordModulus](ChordModulus.lean), `finite`, [ChordLimit](ChordLimit.lean), `eventual`. |

The weight arguments use rational scalars, including rational targets and positive errors. The paper gives the direct argument over the reals and the passage by approximation outside Lean. [WeightBridge](WeightBridge.lean) includes the preliminary estimate of Section 14. The other Weight modules preserve intermediate estimates. [ChordComparison](ChordComparison.lean) compares the new bound with the intermediate estimate of [WeightSharpen](WeightSharpen.lean).

## Reproduction

From a checkout of this repository, with Git, elan, Python 3.10+ and sha256sum installed, run

```sh
set -eu
cd centered-replies
sha256sum -c SHA256SUMS
python3 -I -B check.py
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Fintype.Card Mathlib.Tactic.FinCases Mathlib.Data.Finset.Max Mathlib.Data.Finset.Powerset Mathlib.Data.Nat.Find Mathlib.Tactic.Linarith Mathlib.Algebra.Order.Field.Rat Mathlib.Tactic.Ring
lake env python3 -I -B verify.py
```

Mathlib is pinned to fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Lean 4.36.0 must report commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. With the dependencies available locally the replay runs offline. It verifies the hash of Pressure, compiles all 45 modules from source in a fresh directory, checks 30 inherited and 97 local reports of standard axioms and runs leanchecker on the 44 local modules. After 17 rejected mutations, the last lines should read

```text
Rejected BadLayer
Rejected BadPrice
Rejected BadExposure
All checks passed.
```

These mutations only check the failure of the altered proofs. The independent Python checks include 55,380 allocations with a prescribed set, 657,701 centred allocations, all three routes, 5,874,245 tests of the arithmetic alternatives, 6,844 rational parameter choices, 10,000 complete layers, 106 target ratios and 299,033 instances of the two-slope comparison. For Theorem 6 the script tests 898,149 and 3,815,238 endpoint cases for the two choices of anchor and compares the rounded bounds at 241,000 parameter pairs. The proofs cover the unbounded statements.

For the article, run `pdflatex -no-shell-escape -halt-on-error paper.tex` twice with a standard TeX Live installation.

## Credits

Fernando Moreno Ruiz directed the project. OpenAI Codex and native Codex agents developed and checked the arguments and prepared the paper. GPT-6.3 Astra Persistent was the requested configuration. The star and matching pattern comes from Plasma AI. Earlier work used Claude Code agents with Opus 5.5 for the path argument and Lean proofs in [cores-lean](../cores-lean/README.md). [RankFamily](RankFamily.lean) adapts their proof from [IgualdadP7](../cores-lean/Erdos644/IgualdadP7.lean) and [Defs](../cores-lean/Erdos644/Defs.lean). The earlier complete example and its mathematical proof were due to OpenAI Codex. Sections 21–22 distinguish the arguments used from previous work. No independent human review or claim of absolute priority is implied.
