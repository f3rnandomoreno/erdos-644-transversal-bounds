# Confinement by three rows in the seven-edge problem

**Fernando Moreno Ruiz · 31 December 2026 · Partial results on Erdős 644(i)**

[Article](paper.pdf) · [LaTeX](paper.tex) · [Reader-side statements](Reader.lean) · [Verification script](verify.py)

Suppose every seven or fewer rows in a k-uniform family admit a two-point transversal. The ground set can be infinite. Let k and T be integers with 3k + 2 ≤ 4T ≤ 4k. Assume every veto of at most T points has a disjoint row. Lists may repeat rows.

* **Every first row.** For any A there are B,C,D with A ∩ B ∩ C empty and union size u satisfying 83T + 8 < 27u + 15k or 47T + 4 < 16u + 7k. The first inequality holds if 59T + 20 ≤ 51k. No hypothesis on a six-row minimum is needed.
* **Positive six-row minima.** Let q minimize the number of degree-four points over six-row lists of maximum degree at most four. If q > 0 and 5T < 4k, then 67T + 13q + 4 < 60k or 15T + 4q < 14k. In particular **67T + 13q + 4 < 60k** if q > 0 and 73T + 16 ≤ 58k.

For T = ⌊(3/4 + ε)k⌋ with fixed 0 < ε < 13/292, the second result gives q ≤ (3/4 − (5 + 2/13)ε)k + O(1) when q is positive. [Spreading](../spreading) gave slope 5. The first result applies also when q = 0. No argument here excludes that case or all smaller positive minima. The universal coefficient 3/4 remains open.

## Reading the proof

| Module | What to check |
|---|---|
| [StrictTriple](StrictTriple.lean) | Two rows with private points rule out equality in the three-colour bound. A spare pair of veto points enforces this condition. |
| [Confinement](Confinement.lean) | The second veto lies in both initial replies. A three-row union Y of size N − e then leaves at most e points of each row outside Y, with e ≤ 3h − 2. |
| [PairGap](PairGap.lean) and [Extension](Extension.lean) | Force an intersection in a forbidden interval. Obtain the four-row extension and the intermediate bound for positive minima. |
| [Balanced](Balanced.lean) | A balanced first split yields 2e + 5 ≤ 5h. The intersection count for that split does not assume the contact bound for the later row. |
| [Strong](Strong.lean) | Preserve private points in two designated blocks. When the exterior veto is not exhausted, exchange one row for two replies. |
| [Slope](Slope.lean) | Apply [Pressure](../pressure) to the exchanged quartet because its pair of small overlap has fewer than q common points. |
| [Reader](Reader.lean) | Restate the principal implications with elementary quantifiers. The positive integer in the second statement may be any common lower bound for all admissible lists. |

Here N is the four-row upper bound, ρ = N − k − T and h = 2ρ − (4T − 3k). The first proof needs a local bound through A on quartets whose first triple has empty intersection. The second proof additionally uses quartets with a pair of small overlap.

## Reproduction

From a checkout of this repository, with Git, elan, Python 3.10+ and sha256sum installed, run

```sh
set -eu
cd confinement
sha256sum -c SHA256SUMS
python3 -I -B check.py
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Fintype.Card Mathlib.Tactic.FinCases
lake env python3 -I -B verify.py
```

The manifest pins Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Lean 4.36.0 must report commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. With the dependencies available locally the replay runs offline. The script checks the hashes of the earlier Pressure and Spreading sources, compiles all ten modules in a fresh directory, checks 38 inherited and 27 new axiom reports, and runs leanchecker on the eight local modules. The last lines should read

```text
Rejected OneExtraPoint
Rejected MissingCapacity
Rejected LostStrictness
Rejected UnpaidRounding
All checks passed.
```

The mutations loosen an exclusive-block capacity, a shared-veto budget or the strictness required in the contradiction, and strengthen the final constant without a new proof. A failed mutated proof is a test of the script. It does not show optimality. The Python check uses exact integers, including the comparison 9,099 versus 9,079 at (k,T) = (13,000,9,880). It does not assume such a hypergraph exists.

For the article, run `pdflatex -no-shell-escape -halt-on-error paper.tex` twice with a standard TeX Live installation. The published PDF was built locally with pdfTeX 1.40.26.

## Credits and scope

Fernando Moreno Ruiz directed the project. OpenAI Codex and native Codex agents developed and checked the arguments, Lean code, scalar controls and text. GPT-6.3 Astra Persistent was the requested configuration. The agent working on the positive minimum proposed the shared second veto and the private-point exchange. A second agent supplied the strict three-colour lemma. Earlier stages used Codex GPT-6.3 Astra and Claude Opus 5.5, including earlier almost-core work. The paper cites the three-colour and two-block precedents and the earlier project results. No human referee or claim of priority is implied.
