# Pair minima and strict five-row slack

**Fernando Moreno Ruiz · 31 December 2026 · Mathematical supplement to [tyzqep](https://erdosproblemaday.com/submission/tyzqep)**

[Article](paper.pdf) · [LaTeX](paper.tex) · [Original paper](../saturation/paper.pdf) · [Original auxiliaries](../saturation/Saturation.lean)

## What changes in this revision

The first reading raised the question of an example satisfying both minima. No such example is known to this project. The complete layers tested there cannot supply one, in **every** rank of the indicated series with m ≥ 2. A concrete first minimizer with four active positions and a better six-position competitor explain the distinction. The review identified no mathematical gap. The external verdict on the original submission is separate from this supplement.

For integer k = 4d + λ, T = 3d + λ, d ≥ 1 and λ ≥ 0, assume every veto of at most T points has a disjoint row. On admissible lists of six rows of maximum degree at most four, first minimize the number q of degree-four points and then the number of covering pairs over **all** first minimizers. Pairs in Lean are ordered, doubling both counts. Put ρ = 3d − q.

* [Theorem 1](Slack.lean) assumes four active positions and d > λ + 2ρ. Every original active deletion has at least T+1 triples outside that row. In addition, the number of degree-four points plus the number of degree-two points in covering pairs is at most 3d−3. In particular ρ ≥ 3. No hypothesis on β is used. This is a finite statement about the original list. The argument includes partners of degree two.
* [Theorem 2](Layer.lean) assumes the rows lie on k+T points and λ < d. Necessarily q = 3d, and no list attaining both minima has four active positions. The complete-layer corollary includes m = 2, 3, 4, 5 and all m ≥ 6.
* The two new theorems use resistance alone and have **end-to-end Lean proofs**. [Reader.lean](Reader.lean) restates them without using the local hypotheses by name. Neither theorem establishes the universal upper bound, a new asymptotic coefficient, or the absence of all four-position minimizers. For the earlier directed replacement, Sections 4–6 give a written verification of the finite exclusion and a guide to the limiting step. The original paper's five auxiliary Lean proofs retain their original scope.

## Replay

From the repository root with elan, git, sha256sum and Python 3.10+ installed, run

```sh
set -eu
cd saturation-v2
sha256sum -c SHA256SUMS
python3 -I -B examples.py
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Fintype.Card Mathlib.Tactic.FinCases Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake env python3 -I -B verify.py
```

The manifest pins Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Lean must be 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. The script checks the SHA-256 digest of the shared [Pressure.lean](../pressure/Pressure.lean), then compiles all four modules in an empty temporary directory with warnings as errors. It checks all printed [axiom reports](axioms.txt) and requires two altered proofs to fail. The negative tests relax λ < d to λ ≤ d in the comparator proof and d > λ + 2ρ to d ≥ λ + 2ρ in the slack comparison. They test the supplied proofs, without asserting optimality.

```text
Pressure 30 standard-axiom reports
Layer 6 standard-axiom reports
Slack 11 standard-axiom reports
Reader 2 standard-axiom reports
Rejected LayerAtEquality
Rejected NoStrictGap
All checks passed.
```

[examples.py](examples.py) independently counts pairs by masks for 203 ranks and by enumerating every point pair for the smaller examples. It rejects a list with degree six and examines all 25 possible covering pair types newly exposed by one deletion. The assertion of P₇ for the classical complete layer is separate. See [the earlier proof](../cores/cores.tex) and [Lean supplement](../cores-lean/README.md). To typeset the article run `tectonic paper.tex` with Tectonic 0.17.0. Check the original hashes before rebuilding.

## Credits and scope

Fernando Moreno Ruiz directed the project. OpenAI Codex with native subagents developed the deletion argument, checked the original manuscript, and prepared the proofs, software and article. Visitación Urquijo is the project name of the AI role that proposed the deletion method. Codex reworked the partner count, supplied the complete-layer comparison and formalized the new statements. The original Saturation work used GPT-6.3 Astra and GPT-6 Luna. Earlier work on the almost-core example involved Claude Opus 5.5 and Codex. There is no claim of independent human review or absolute priority.
