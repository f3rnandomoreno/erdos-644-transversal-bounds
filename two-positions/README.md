# Retaining two positions in the seven-edge problem

**Fernando Moreno Ruiz · 31 December 2026 · Partial results on [Erdős 644(i)](https://www.erdosproblems.com/644)**

[Article](paper.pdf) · [LaTeX](paper.tex) · [Combined theorem](FixedThreshold.lean) · [Equality](SevenReader.lean) · [Replay](verify.py)

For each n ≥ 3 there is a family of sets of size k = 30n on 2k points with transversal number 23n. Every six rows admit a two-point cover. Some six-list has maximum degree three, so the minimum q of the number of degree-four points over lists of maximum degree at most four is zero. Lists permit repetitions.

**The family fails the seven-row hypothesis.** Its purpose is to show exactly how far a combination of necessary conditions can go in the zero-minimum case. The universal coefficient 3/4 in Question 1 remains open.

* **Two retained positions.** Give any six-list the load M = ∑ dₓ(dₓ − 3)₊, counting positions. Retain two positions from any list with M ≤ ℓ, then add five arbitrary rows. Every such selection has a two-point cover exactly when ℓ < 24n. The same threshold holds if one tests only source lists of maximum degree four. At equality a failing test requires two copies of each reference and two bases covering the core. One reference and one base must be retained.
* **Simultaneous tests.** This same family satisfies the conclusions of [Live points and six-row contacts](../live-contacts/paper.pdf), Theorems 1, 3 and 4, over their parameter ranges. This includes a single choice before all allowed extensions of the veto. The common traces with their actual partners hit the family but cost too much. The example also satisfies the first escape inequality in [Confinement](../confinement/paper.pdf), a strengthened exterior estimate and has fractional transversal number exactly 2.
* **One reference and six fixed vetoes.** Write m = 3n. If each veto is fixed in advance in the core and its reply is an arbitrary disjoint retained base, the least possible largest veto forcing failure with the reference is ⌈15m/2⌉ plus one precisely when m ≡ 2 (mod 4). This restriction on the replies is essential. The construction does not place arbitrary replies to a veto inside a prescribed support in the general problem.

## Reading the evidence

| Files | Scope |
|---|---|
| [JointReader](JointReader.lean), [CompleteBarrier](CompleteBarrier.lean), [FixedThreshold](FixedThreshold.lean) | The same restriction for all tests. See `PairBarrier.Data.joint_threshold` and the fields of `JointBarrier`. |
| [SevenWidth](SevenWidth.lean), [SevenSharp](SevenSharp.lean), [SevenMixed](SevenMixed.lean) | Every base in a failing list with one reference has width between 3m and 6m on its side. Endpoint patterns and combinations of widths. |
| [SevenReader](SevenReader.lean), [SevenBoundary](SevenBoundary.lean) | The necessary structure at equality. |
| [PlasmaReader](PlasmaReader.lean), [TrimReader](TrimReader.lean), [TrimLimits](TrimLimits.lean) | Live traces, the restriction and the cutoff. |
| [JointFraction](JointFraction.lean) | Exact fractional value with rational weights. Section 12 gives the argument for real weights. |
| [MaskParity](MaskParity.lean), [MaskCost](MaskCost.lean), [FixedReply](FixedReply.lean) | The parity obstruction, sharp fixed-veto price and permitted base replies. |

## Reproduction

From a checkout of this repository, with Git, elan, Python 3.10+ and sha256sum installed, run

```sh
set -eu
cd two-positions
sha256sum -c SHA256SUMS
python3 -I -B check.py
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Fintype.Card Mathlib.Tactic.FinCases Mathlib.Data.Finset.Prod Mathlib.Tactic.Linarith Mathlib.Algebra.Order.Field.Rat Mathlib.Tactic.Ring
lake env python3 -I -B verify.py
```

Mathlib is pinned to fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Lean 4.36.0 must report commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. The offline replay checks the hashes of 30 shared modules from Pressure, Spreading and Live, compiles all 91 modules from source in a fresh directory, checks 200 inherited and 179 local axiom reports, and runs leanchecker on the 61 local modules. The last lines should read

```text
Rejected BadIndex
Rejected BadCharge
Rejected BadRadius
Rejected BadTrim
Rejected BadFrame
Rejected BadMass
Rejected BadBoundary
Rejected BadResidue
Rejected BadFeasibility
All checks passed.
```

These mutations only test that the altered proofs fail. The separate integer checks include 6,475 small sublists, 792 fixed-pair cases, 292 tests of independent replies, 530 sampled frames, 62,750 parameter checks and 359,999 radius checks. The unbounded statements use proofs. To build the article, run `pdflatex -no-shell-escape -halt-on-error paper.tex` twice with a standard TeX Live installation.

## Credits and scope

The [two-reference family and the star and matching design](https://github.com/plasma-ai/erdos/blob/3a9c2e48d1d96fb54e1bc157b6ad85f916a11cf1/wiki/research/erdos_644/disjoint_reference_families.md) are due to Plasma AI. Fernando Moreno Ruiz directed this project. OpenAI Codex and native Codex agents developed and checked the restriction, proofs, formalization, examples and manuscript. GPT-6.3 Astra Persistent was the requested configuration. Earlier work on anchored paths used Claude Code with Opus 5.5. Section 13 identifies the antecedents and the scope of the contribution. No independent human review or claim of absolute priority is implied.
