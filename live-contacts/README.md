# Live points and six-row contacts in the seven-edge problem

**Fernando Moreno Ruiz · 31 December 2026 · Partial results on Erdős 644(i)**

[Article](paper.pdf) · [LaTeX](paper.tex) · [Simultaneous statement](Simultaneous.lean) · [Prescribed pairs](PairAll.lean) · [Replay](verify.py)

Let H be k-uniform, k ≥ 1, on any ground set. Lists permit repetitions. Suppose every list of at most seven rows admits a two-point transversal and every veto of at most T points has a disjoint row. Use integers with 3k ≤ 4T ≤ 4k. Put λ = 4T − 3k. All three results below apply even if some six-list has maximum degree three.

* **One family of replies.** For λ ≥ 2, fix A and D, a half I of A of size ⌈k/2⌉ and a set J of T − ⌈k/2⌉ points in D outside A. Every A admits such a D. Choose B,C as in Theorem 1 and put X = A ∪ B ∪ C. Points occurring in covering pairs of A,B,C,D are live. For **any** extension S of D ∩ X to ⌈3k/4⌉ points inside D, the family avoiding S has transversal number greater than ⌊λ/4⌋. Each of its rows contains more than (T + ⌊λ/2⌋ + δ)/2 live points outside D, with δ counting the nonlive points in D ∩ X. Every three of these traces meet. For any two traces, their intersection together with its actual partners in D hits all of H. The paper also gives a bound involving the positive six-row minimum before loss of nonlive points, with an explicit range for avoiding this loss.
* **Six positions.** Write U for the union of any six rows. Put M = ∑ dₓ(dₓ − 3)₊, counting positions. If 5M ≤ k then every A in H satisfies 32|A ∩ U| + 2M > 9k. In particular every six-list of replies to the common S above has 5M > k. There is a subfamily there of transversal number greater than λ/8 with all pair intersections larger than 5T/9.
* **Any prescribed pair with |A ∩ B| ≤ k − T.** Even at λ = 0, there is a row D and a veto Z inside D of size T − ⌊(7T − 5k)/9⌋ such that **every** two replies F,G satisfy 3|F ∩ G ∩ (A ∪ B)| > 2T − k. The reply family has transversal number greater than k/36. A subfamily with transversal number greater than k/72 also has all pair intersections larger than 5T/9.

The first and third choices are separate. A point live on four rows can lose all partners on six rows. There is no upper bound of T here for the displayed transversal of H. On a ground set of size at most 2k the last estimates follow from counting. The universal coefficient 3/4 remains open.

## Guide to the proof

| Entry | Scope |
|---|---|
| [Partners](Partners.lean) and [LiveCuts](LiveCuts.lean) | Use both orientations of a product of viable endpoints after a reply. Track the actual partners for the next reply. |
| [FiveCost](FiveCost.lean), [LiveGain](LiveGain.lean), [UniversalGain](UniversalGain.lean) | Count the effect of five positions, including private points, before and after projection. |
| [Triangle](Triangle.lean), [Contact](Contact.lean), [Reader](Reader.lean) | Prove the incidence bound, including the case of two large contacts. |
| [Cluster](Cluster.lean), [Optimal](Optimal.lean), [CommonBridge](CommonBridge.lean) | Split replies using contact with D, then extract a class with large intersections. |
| [Simultaneous](Simultaneous.lean) | Combine the estimates with the prescribed data, the choice of the minimum and all permitted S. |
| [PairPayment](PairPayment.lean), [MinimumPair](MinimumPair.lean), [PairAll](PairAll.lean) | Use two protected cuts or the original support for a prescribed pair. |
| [ThreeFamilies](ThreeFamilies.lean), [FourCuts](FourCuts.lean) | Further restrictions on classes of traces and cuts. |

## Reproduction

From a checkout of this repository, with Git, elan, Python 3.10+ and sha256sum installed, run

```sh
set -eu
cd live-contacts
sha256sum -c SHA256SUMS
python3 -I -B check.py
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Fintype.Card Mathlib.Tactic.FinCases
lake env python3 -I -B verify.py
```

The manifest pins Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Lean 4.36.0 must report commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. With the dependencies available locally the replay runs offline. The script checks the hashes of the earlier Pressure and Spreading sources, compiles all 30 modules from sources in a fresh directory, checks 38 inherited and 162 local axiom reports, and runs leanchecker on the 28 local modules. The last lines should read

```text
Rejected OneExtraDistinct
Rejected SmallerVeto
Rejected LargerSupport
Rejected StrongerExterior
Rejected EarlierGain
Rejected MoreResistance
Rejected LargerTrace
All checks passed.
```

These deliberately modified proofs test the verifier. Their failure does not establish optimality. The independent small tests check 65,536 four-row cuts, 998,850 instances of two further rows on four points, five- and six-position masks, and 180,900 integer parameter pairs. They do not prove the unbounded statements.

For the article, run `pdflatex -no-shell-escape -halt-on-error paper.tex` twice with a standard TeX Live installation. The published PDF was built locally with pdfTeX 1.40.26.

## Credits and scope

Fernando Moreno Ruiz directed the project. OpenAI Codex and native Codex agents developed and verified the proofs and prepared the text. GPT-6.3 Astra Persistent was the requested configuration. Earlier work used Codex GPT-6.3 Astra. Claude Code agents using Opus 5.6 and 5.5 joined earlier exploratory discussions for the Energy manuscript. Section 15 cites the earlier product, residual-family, endpoint-update and omission-mask arguments and identifies the contributions of previous project papers. No independent human review or claim of priority is implied.
