# Four rows force a gap in the six-row minimum

**Fernando Moreno Ruiz · 31 December 2026 · Partial result on Erdős 644(i)**

[Article](paper.pdf) · [LaTeX](paper.tex) · [Lean proof](Spreading.lean) · [Independent formulations](Reader.lean)

Suppose every seven or fewer rows in a k-uniform family admit a two-point transversal. Let T be an integer with 3k+2 ≤ 4T ≤ 4k. Assume every veto of at most T points has a disjoint row. The ground set can be infinite.

* **Theorem 1.** Every A,B with |A ∩ B| ≤ ⌈k/2⌉ have an extension U,V with A ∩ B ∩ U empty and |A ∪ B ∪ U ∪ V| ≥ 3T + 1 − ⌈k/2⌉.
* **Theorem 2.** Of all lists of six rows with maximum degree at most four, minimize the number q of degree-four points. Lists can repeat rows. Either q = 0 or **10T + 2q < 9k**. This excludes every positive minimum with 4T − 3k ≥ 2(3(k − T) − q). It does not bound the transversal number at 3k/4, resolve the smaller minima or address Q2.

Theorem 1 needs no six-row minimum. The extra veto point in odd rank forces strictness in a three-colour argument. Theorem 2 combines it with [the earlier pressure estimate](../pressure/README.md). The article derives the empty-intersection instance directly. The Lean proof imports the existing general result. The complete-layer boundary discussion cites the earlier [almost-core proof](../cores/cores.tex) and [Lean supplement](../cores-lean/README.md).

## Replay

From the repository root, with elan, git, Python 3.10+ and sha256sum installed, run

```sh
set -eu
cd spreading
sha256sum -c SHA256SUMS
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Fintype.Card Mathlib.Tactic.FinCases
lake env python3 -I -B verify.py
```

The manifest pins Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Lean 4.36.0 must report commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. The input file ../pressure/Pressure.lean is checked by SHA-256. The script compiles it, Spreading and Reader into a fresh temporary directory, checks all axiom reports and rejects two changed proof scripts. Downloading the dependencies requires network access. With a populated package cache the replay runs offline.

Expected final lines

```text
Pressure 30 standard-axiom reports
Spreading 8 standard-axiom reports
Reader 2 standard-axiom reports
Rejected TooSmallMargin
Rejected Overspend
All checks passed.
```

The first control weakens the margin in the strict three-row argument from 3k + 2 ≤ 4T to 3k + 1 ≤ 4T. The second allows one extra point in a veto. The test requires the corresponding arithmetic proof to fail. This failure alone says nothing about alternative proofs. The boundary example in the paper shows why the margin matters in Theorem 2.

The statements Reader.forced_union and Reader.gap spell out the hypotheses independently of the definitions in Pressure. The second accepts any positive lower bound q for the number of degree-four points in every admissible list. The code proves existence of a minimizing list. The checked declarations depend only on standard axioms as recorded in [axioms.txt](axioms.txt) and [the Pressure reports](../pressure/axioms.txt).

To build the article separately use `tectonic paper.tex` with Tectonic 0.17.0. Use `-C` for cached-only compilation. Verify the distributed hashes before rebuilding as PDF metadata can change.

## Credits and limits

Fernando Moreno Ruiz directed the project. OpenAI Codex and native subagents developed the new mathematics, reviewed it and produced the article, software and formalization. Simón Alarcón and Berta Requena are project names for AI roles contributing the pair extension and an independent path argument respectively. The older Pressure work used GPT-6.3 Astra. Claude Opus 5.5 contributed to earlier stages including the almost-core work. The references in the article identify the antecedents of the three-colour construction, parity and pressure. No independent human verification or priority is claimed.
