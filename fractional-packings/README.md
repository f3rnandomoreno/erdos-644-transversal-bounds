# Four-row inequalities and fractional packings

**Fernando Moreno Ruiz · 1 January 2027 · Partial results for [Erdős 644(i)](https://www.erdosproblems.com/644)**

[Article, 29 pages](paper.pdf) · [LaTeX](paper.tex) · [Proof runner](verify.py) · [Independent finite checks](check.py) · [File hashes](SHA256SUMS)

## What changes for the three-quarter question

Let P7 mean that any seven positions, with repetitions allowed, admit a two-point transversal. If a family of rank k ≤ 4m satisfies P7 and τ > 3m, write b = (250m+1)/248 and s = floor(k²/b). Even for an infinite family we obtain the following conclusions.

* Independent draws from any one finitely supported law have mean intersection at least b. There is also a single list of 371 positions whose total contact with **each** row is at least 371m+2.
* The minimum fractional cover is attained with rational weights on at most s points. Its mass is at most k/b, strictly below 124k/(125m). All fractional matchings obey the same bound. The previous estimate was 3600k/(3601m) in [Mean intersections](../energy.tex).
* A subfamily of at most binomial(k+s,s)+6 rows simultaneously preserves the integral and fractional optima, the responses to every veto of at most s points and a prescribed minimizing six-list whenever available. This uses the classical Bollobás set-pairs inequality.

For k-uniform rows with τ > T, let q be the minimum number of points of degree four on a six-list with maximum degree at most four. Here 0 ≤ T ≤ k. For a cover of mass M, if 3k+8h ≤ 4T and 3k(M−2) ≤ 2h, deleting the h heaviest points and retaining the rows missing them gives a residual family with τ > T−h, fractional cost at most 2−h/(3k) and q at least h. In particular a hypothetical excess εk and M ≤ 2+o(1) would yield a positive minimum of order k while keeping at least half the excess up to rounding. This works even if the original minimum was zero.

At mass two there is a single positive support contained in the triple points of **every** degree-three six-list. If such a list exists, the support has size between 2T and 2k and meets every row in at least T points. Membership in a covering pair is a further condition. We also obtain a bound on the cost of covering balls in a graph of possible row exchanges.

The two weighted vetoes and repeated deletion of fourfold points improve the asymptotic lower bound for τ* at liminf T/k ≥ 5/6 to 2853/1450, or 11553/5800 for q=o(k). All these are necessary conditions. It remains to rule out the positive minima in the residual and to treat larger fractional costs. No universal three-quarter bound follows here.

## Reproduction

Use a complete copy of this repository, since shared modules are used directly from their sibling directories. With Lean 4.36.0, its matching leanchecker, Python 3.10 or later and the pinned Lake environment, run from this directory

```sh
sha256sum --check SHA256SUMS
python3 -I -B check.py
lake exe cache get
lake env python3 -I -B verify.py
```

If the pinned dependencies are already compiled and exposed on LEAN_PATH, the equivalent last command is `python3 -I -B verify.py`. The checker verifies the exact Lean commit and all 55 shared Lean source fingerprints. It uses a fresh directory, compiles the 133 modules in order with warnings as errors, compares the 169 local printed reports against [axioms.txt](axioms.txt) and invokes leanchecker on the 78 local modules. The 334 printed dependency reports in all contain only propext, Classical.choice and Quot.sound. Moves is a shared definition module with no reports. The 36 altered proofs must fail. A negative test says nothing about alternative proofs of the altered statement.

The program [check.py](check.py) includes 32,767 families on four points, 1,572,816 veto decisions, 163,835 minimal representative tests, 96,264 stability comparisons, 640,363 residual six-lists and 2,229 distinct exchange links. Some checks are purely numerical. The five-point cover tests do not require P7. The formalized results use rational weights. Approximation by real laws, truncation on arbitrary ground sets and the asymptotic statements are proved in writing.

The main entry points are [DualComplete](DualComplete.lean), [DualLists](DualLists.lean), [DualEnergy](DualEnergy.lean), [DualOptimal](DualOptimal.lean), [DualPreserve](DualPreserve.lean), [ThresholdBound](ThresholdBound.lean), [ThresholdResidual](ThresholdResidual.lean), [CommonShift](CommonShift.lean), [CommonTight](CommonTight.lean) and [CommonSeparation](CommonSeparation.lean). Run `pdflatex -no-shell-escape -halt-on-error paper.tex` twice on a standard TeX Live installation to typeset the article.

## Contributions

Fernando Moreno Ruiz directed the project. OpenAI Codex with native agents developed, wrote, formalized and checked the arguments. A native GPT-6 Luna agent also reviewed Sections 24–27. The earlier product discussions in [1](../energy.tex) included Claude Code with Opus 5.6 and Opus 5.5. Opus 5.5 assisted the earlier work credited in [7](../anchors-v2/paper.tex). No new Opus execution or independent human verification is claimed. The article distinguishes earlier results, including the projected trace argument of L. López Sanz and OpenAI Codex, from the contributions here.
