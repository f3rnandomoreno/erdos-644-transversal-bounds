# Successive replies and common live points

Fernando Moreno Ruiz · 1 January 2027 · Partial results on Erdős 644(i)

[Article, 48 pages](paper.pdf) · [LaTeX source](paper.tex) · [Proof guide and credits](paper.tex#L994) · [Source checksums](SHA256SUMS)

Let H be a family of k-sets in which every list of at most seven rows admits a covering pair of points. Assume its transversal number exceeds T and put λ = 4T − 3k. A veto of size at most T always has a disjoint reply. We seek a cheap transversal or a seven-row contradiction when T ≥ (3/4+ε)k.

## Main results

1. Parts I–II choose a first reply before the last two veto budgets are divided. For a set Y of size at most k+T+c containing a row, initial budget r and combined later budget B are possible if 2c+2r+4B+γ(k) ≤ λ. The residue correction γ is 0 for k divisible by four, 2 for k congruent to two, and 3 for odd k. The three replies share an exterior point. There are also bounds for unanchored sets and a cost test when the obstructing division varies by row. The separating examples fail the seven-row hypothesis. Their role is to test the strength of the exterior conclusions taken alone.
2. Part III prescribes a set S of ⌈3k/4⌉ points in a row D. Among rows missing S it finds many common points on the live side of a compatible four-row list. Each such point has a partner making a covering pair for the specified list. Part IV prices the exceptional veto X when **all three replies** must remain outside S ∪ X. It also lets a prescribed extra row E precede the choice of X and the four-row list follow the first reply.
3. Part V proves a deletion lemma for arbitrary families. Each failed test on a subset of a finite set L pays for its veto by discarding that subset. With a,b positive integers there are X and U ⊆ L with a|X|+|U| ≤ |L|. Each surviving row meets at most (|L|−|U|)/b discarded points. Every nonempty P ⊆ U has a reply missing X and any additional veto of size ≤ |P|/a and containing more than |P|/b of the target points.
4. Write j = ⌊λ/4⌋ ≥ 1 and take bj ≥ k. With L = E, a = 2b, the surviving family has transversal number greater than ⌊j/2⌋. We may start with any surviving F and then specify any compatible four-row list. If (2b)ⁿ h ≤ j, an adaptive sequence of n new replies retains at least h live points common to E, F and all the replies. Each such point gives a pair covering the 6+n selected positions. At fixed positive excess this permits logarithmic depth with distinct new rows, polynomially many common points and fresh vetoes and erasures along each history.

These are necessary conditions. Even the last statement does not imply a covering pair for an arbitrary eight-row list. The set consisting of an initial live intersection and all its partners covers H, but its cost has not been bounded by T. The universal three-quarter bound remains open.

## Reproduction

Use a complete copy of the repository, since shared modules are read from sibling directories. With Lean 4.36.0, its matching leanchecker, Python 3.10 or later and the pinned Lake environment, run from this directory

```sh
sha256sum --check SHA256SUMS
python3 -I -B check.py
python3 -I -B arithmetic.py
python3 -I -B divisions.py
python3 -I -B pruning.py
lake exe cache get
lake env python3 -I -B verify.py
```

With compiled dependencies already exposed on LEAN_PATH, the equivalent last command is `python3 -I -B verify.py`. The checker verifies the exact Lean commit and all 59 shared Lean source fingerprints. It uses a fresh directory, compiles all 117 modules in order with warnings as errors, checks the 159 printed local reports against [axioms.txt](axioms.txt) and invokes leanchecker on the 58 local modules. The 422 printed reports across all modules use only propext, Classical.choice and Quot.sound. Moves is a shared definition module with no reports. The verifier requires 34 specific altered proofs to fail. Those tests concern these proofs and do not establish falsity of the changed statements.

The independent finite calculations include 736,514 maximal anchored budget cases through rank 96, two exterior transfer checks through margin 500, 1,356,770 fixed and adaptive bounds and 113,183 opposite-edge assignments. [divisions.py](divisions.py) includes all 32,767 nonempty families of nonempty subsets of four points for each of two continuation tests. [pruning.py](pruning.py) includes all 65,536 families on four points, allowing the empty row and family, on two supports for each of four price pairs, plus 23,280 integer steps of (V.5). These checks supplement the proofs.

The main entry points include [EscapeProfile](EscapeProfile.lean), [ReviewChoice](ReviewChoice.lean), [ReviewMinimum](ReviewMinimum.lean), [LockSupport](LockSupport.lean), [LockFrame](LockFrame.lean), [OrderedPrices](OrderedPrices.lean), [ClosedPrices](ClosedPrices.lean), [ClosedChain](ClosedChain.lean), [PrunePrice](PrunePrice.lean) and [PruneUniform](PruneUniform.lean). The finite geometric criterion and its covering-pair statement are proved formally. The asymptotic depth, branching count, weighted applications and examples marked as written in the paper are mathematical arguments in the text. Typeset the article with two passes of `pdflatex -no-shell-escape -halt-on-error paper.tex` in a standard TeX Live installation.

## Credits and context

Fernando Moreno Ruiz directed the project. OpenAI Codex with native agents developed, wrote, formalized and checked the results. Native GPT-6 Luna agents reviewed quantifiers and costs in Parts II–V and contributed the integer price refinement in Part IV. These are AI checks. The earlier almost-core strategy involved Claude Code with Claude Opus 5.5. No new Opus execution or independent human verification is claimed. The paper cites the stars and matchings of Plasma AI, the projected trace work of L. López Sanz and OpenAI Codex, and the earlier articles whose precise statements are used. No absolute priority is claimed.
