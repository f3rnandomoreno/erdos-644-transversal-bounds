# Four anchors in dense intersecting families

**Fernando Moreno Ruiz · 31 December 2026 · A mathematical supplement to [5pfhbu](https://erdosproblemaday.com/submission/5pfhbu)**

[Article](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](Anchors.lean) · [Sample point sets](k97.json) · [Original construction](../anchors/README.md)

## Result and limit

For every k ≥ 97 write k = 10m+r with 0 ≤ r < 10. We give an intersecting k-uniform family on 2k points of transversal number 8m+2 max(0,r−6) > 3k/4 and fractional transversal number two. Its density tends to one half, the most possible for an intersecting family on this layer. There is a unique six-row minimum of maximum degree three up to permutation. Any four anchors from this minimum always admit a covering pair with any three family rows. Every triple of distinct anchors has a failing extension. Seven additional rows also fail the test.

This identifies a specific limit on the Q1 reduction. Even for a dense intersecting family, one cannot derive the desired asymptotic upper bound solely from tests retaining four positions of that minimum. The example fails P₇ globally. It gives no counterexample to the universal conjecture. The weighted construction removes the divisibility restriction in the earlier example. The new block lemma applies to that original example too.

## Proof map

* [Anchors.lean](Anchors.lean) proves the mask lower bound and block constancy in arbitrary finite rank. The key step pairs complementary labels by a permutation. If the seven rows have no covering pair, the total omission count forces equality for every matched pair.
* `originalProtection` proves protection under the original 45 requirements and the mod-seven rule. `weightedProtection` proves protection for rows that are anchors or meet at least thirteen blocks and satisfy the stated weight rule. Both use the explicit structural assumptions in the file. The abstract uniqueness theorem takes any separator and the common point condition for triples of anchors.
* The file also checks arithmetic for unequal and balanced lengths, the two failure criteria and the seven cyclic masks. The construction of the blocks, weights, rows and matching, the resistance argument, density and fractional transversal number remain written proofs. There is no claim of an end-to-end formalization of Theorem 1.
* [witness.py](witness.py) constructs explicit point sets. [check.py](check.py) reconstructs the labels, marks and scores independently from the lengths. It counts pair types by omission masks and checks selected ranks directly by trying every first endpoint and intersecting the rows missing it. The finite tests supplement the proof and do not enumerate all rows of these families.

## Replay

From the repository root with elan, git, Python 3.10+ and sha256sum installed, run

```sh
set -eu
cd anchors-v2
sha256sum -c SHA256SUMS
python3 -I -B check.py
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Data.Finset.Powerset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Fintype.Card Mathlib.Tactic.FinCases Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake env python3 -I -B verify.py
```

Mathlib is pinned at fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The verifier checks Lean 4.36.0 commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. It compiles the source in a fresh directory, matches the [standard axiom reports](axioms.txt) and requires two altered proofs to fail. The mutations lower the threshold from thirteen labels to twelve and relax the list length in the modular rule from fewer than seven to at most seven. These controls test this proof only.

Expected output includes

```text
Rejected row weight
Rejected pair survived
Rejected all triples
312 profiles, 6552 seven-row failures, 1248 veto replies
45 quartet requirements
All construction tests passed.
Anchors 21 standard-axiom reports
Rejected TooFewBlocks
Rejected SeventhPosition
All checks passed.
```

## Format of the witness

Use `python3 -I -B witness.py` to print the rank 97 example. Each hexadecimal integer is a bitset of points, starting at bit zero. Index the anchors by bits 0 through 5. Sort the three-bit labels containing bit 0 as integers. For each in turn, allocate a block of the given length, then a block of the same length for its complement. The first point in each block is marked. Each key in `triples` is a decimal three-bit label for the chosen anchor triple. Its four extra rows are F followed by the three F_i in increasing index order. The `free` list contains seven further rows. The `replies` list consists of veto and reply pairs.

Typeset with `tectonic paper.tex` using Tectonic 0.17.0. Check the original hashes before rebuilding.

## Credits

Fernando Moreno Ruiz directed the project. OpenAI Codex with native agents developed, reviewed and formalized the arguments, wrote the paper and ran the checks. Berta Requena is the project name of the AI role proposing the weighted construction. The original modular construction, neighborhood observation and two-veto criterion are credited separately in the [earlier paper](../anchors/paper.pdf). The project previously used Claude Opus 5.5 for other results, including the almost-core work. No independent human verification or priority is claimed.
