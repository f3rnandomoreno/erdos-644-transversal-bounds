# Transversal bounds for Erdős problem 644

**Fernando Moreno Ruiz · 21 December 2026 · Partial results for review**

Let $P_r$ mean that every subfamily of at most $r$ edges of a $k$-uniform hypergraph has a transversal of size at most two. Let $f(k,r)$ be the maximum possible transversal number of the whole family.

| Result | Write-up | Comparison |
|---|---|---|
| $f(k,7)\le\lceil 157k/187\rceil+1$ for every $k\ge1$ | [Refined bound](refined.pdf) · [LaTeX](refined.tex) | The coefficient decreases by $2/4675$ from $21/25$ and by $1/748$ from $37/44$. |
| $f(k,7)\le\lceil 21k/25\rceil+1$ for every $k\ge1$ | [First paper](seven.pdf) · [LaTeX](seven.tex) | The coefficient decreases by $1/1100$ from [Crick's $37/44$](https://github.com/Keven-Crick/erdos-644-property-7-2-upper-bound). |
| $f(k,8)\le\lceil 4k/5\rceil$ for $k\ge2$, and $f(1,8)=2$ | [Companion paper](eight.pdf) · [LaTeX](eight.tex) | For $k\ge2$ the integer bound saves one point, or two if $5\mid k$, over [Crick's $\lfloor4k/5\rfloor+2$](https://github.com/Keven-Crick/erdos-644-property-r2-transversal-bounds). |

These three bounds allow infinite families. If the test is only on exactly $r$ distinct edges, take the maximum of the bound and $r-1$. The papers leave open the conjecture $f(k,7)=(3/4+o(1))k$ and the general existence of the limits for fixed $r$. See [problem 644](https://erdosproblemaday.com/problem/644) and [Thomas Bloom's entry](https://www.erdosproblems.com/644).

## Six-row minima and the four-anchor obstruction · 31 December 2026

[Proof guide and joint replay](review-2026-12-31/README.md) · [Pressure](pressure/paper.pdf) · [Spreading](spreading/paper.pdf) · [Saturation](saturation/paper.pdf) and [supplement](saturation-v2/paper.pdf) · [Anchors](anchors/paper.pdf) and [supplement](anchors-v2/paper.pdf)

For $P_7$ and $\tau>T$ with $3k+2\le4T\le4k$, the minimum number $q$ of degree-four points over six-row lists of maximum degree at most four satisfies $q=0$ or $10T+2q<9k$. The supplements treat a second minimization over covering pairs and show why keeping four anchors cannot suffice, even for dense intersecting families. The universal coefficient $3/4$ remains open.

## Review supplements · 26 December 2026

[Lean proof of the final step](last-step/README.md) for the 157/187 paper. Given the compact triple and gap from the earlier sections, it constructs the actual replies and proves the finite-family bound.

[Further checks](second-reading/README.md) cover the even-rank examples in [version 5.2 of the coset paper](cosets/cosets.pdf), the final two sections of the 157/187 proof and the reading order for selection and exchange. The [Fano paper](fano/fano.pdf) expands the proof of Lemma 2.

[Four proof guides and replay instructions](review-2026-12-26/README.md) cover selection and exchange, local-score rounding, the 157/187 proof and pencil-and-line certificates. The guides record which steps remain written arguments. The revised coset paper clarifies the nonempty case in Remark 15.

## Amplification along ordered chains · 26 December 2026

[Paper](amplification/amplification.pdf) · [Sources and checks](amplification/README.md)

For each fixed r ≥ 3 and fixed chain budget w, the normalized extremal transversal number for families shifted within w chains converges. For any diverging sublinear budget, its limit is the supremum of the fixed-budget limits. The unrestricted implication requires near-extremal families with sublinear chain count.

## Seven-edge transversals for paired binary labels · 26 December 2026

[Paper](paired/paired.pdf) · [Sources and checks](paired/README.md)

For the complete layer of k-sets with a prescribed binary sum and paired equal labels, $P_7$ and $8n≤17k$ imply $4τ≤3k+34$. The label dimension is unrestricted.

## Integral bounds for block profiles · 26 December 2026

[Paper](profiles/profiles.pdf) · [Sources and checks](profiles/README.md)

Sharp results for complete profiles in two blocks and bounds for further classes with symmetry.

## Critical families and fixed points · 26 December 2026

[Paper](critical/critical.pdf) · [Sources and checks](critical/README.md)

A reduction and a quantitative reachability theorem for the seven-edge problem, with a companion Lean project.

## Prescribed edges at the Fano threshold · 26 December 2026

[Paper](fano/fano.pdf) · [Sources and checks](fano/README.md)

For $6n\le 11k$ we characterize the pairs and empty-intersection triples in the complete layer that extend to seven edges with no transversal pair. The boundary admits an additional family of triples.

## Rank four · 26 December 2026

[Paper](f47/f47.pdf) · [Sources and checks](f47/README.md)

Every four-uniform family with $P_7$ has a transversal of at most three points. Equality holds on six points. The package includes a finite certificate, two checkers and an abstract descent lemma in Lean.

## Local scores and linear tests · 26 December 2026

[Paper](scores/scores.pdf) · [Proofs and sources](scores/README.md)

For fixed sample size $r$, we obtain a sharp limiting coefficient for local score families under a uniform sublinear block cost. We also give an obstruction to extracting such subfamilies near the seven-edge threshold from below, and a separate bound for many linear tests. These are restricted results. Neither question is settled for arbitrary families.

## Review notes for the three original submissions

**22 December 2026** · [Four-page supplement](review-2026-12-22/review.pdf) · [Sources and exact checks](review-2026-12-22/README.md) · [Guide to the remaining proof steps](review-2026-12-22/CHECKPOINTS.md)

| Original entry | Page | What the supplement adds |
|---|---|---|
| [dyag9m](https://erdosproblemaday.com/submission/dyag9m) | 1 | Each of the seven inequalities in Section 8 of the $21/25$ paper is matched to its input profile, slack and rounding allowance. |
| [pevrcm](https://erdosproblemaday.com/submission/pevrcm) | 2 | A standalone finite version of Lemma 4, with exhaustive checks on eight points and two boundary cases. |
| [5e55xt](https://erdosproblemaday.com/submission/5e55xt) | 3–4 | A 22-vertex parity family with an explicit optimal law. Corollary 8 gives the fractional estimate and Corollary 9 concerns separation. A separate certificate checks the local seven-edge condition. |

Run `python3 -I -B review-2026-12-22/run.py` from the repository root with Python 3.10 or later. These notes clarify the linked versions. The original manuscripts and claims are unchanged.

## Two addenda on seven-edge transversals

**22 December 2026** · [Proofs, sources and reproduction instructions](addenda/README.md) · [Guía ilustrada en español](addenda/guia.pdf)

* [Two adaptive queries](addenda/narrow.pdf) proves $\tau\le\lceil787k/1000\rceil+3$ for $k$-uniform families with $P_7$ on at most $15k/8$ points. The proof uses 24 explicit assignments and an integral matching.
* [A path bound for anchored almost-cores](addenda/path.pdf) reduces the exterior term in Plasma AI's anchored criterion from $3d$ to $3d/4$ for $d+s\le a$. The full bound is $\tau\le3(a+d+s)/4+c/2+5/4$ with the parameters defined in the paper.

The first result restricts the ground size. The second requires a suitable core. Both leave the unrestricted coefficient in the first table unchanged. These addenda arose from work by Claude Code and OpenAI Codex under Fernando Moreno Ruiz's direction.

## Integral and fractional transversals

**22 December 2026** · [Paper](fractional/fractional.pdf) · [Source and checks](fractional/README.md)

For families with $P_7$ and any fractional cover of weight $z$, $\tau\le k(4z-1)/8+9/8$, with equality for $\binom{[7m+2]}{4m+1}$, and $\tau\le((6k+5)(z-1)+3)/(4z-1)$ for $z\le2$. A family with $\tau\ge(3/4+\varepsilon)k$ therefore needs $\tau^*\ge7/4+2\varepsilon-9/(4k)$. The proof uses the path bound above. It does not change the unrestricted coefficient in the first table. A [single self-contained paper](cores/cores.pdf) combining the path bound and this result is in `cores/`.

## Mean intersections, fractional transversals and separated edges

The [mean intersection paper](energy.pdf) ([source](energy.tex), [checks](energy_checks.py)) concerns finite families satisfying $P_7$. Suppose the edges are nonempty and have size at most $k\le 4m$, with integer $m\ge1$. Suppose also that the integer transversal number $\tau$ exceeds $3m$.

* **Theorem 1 and Corollary 8.** If $A,B$ are independent edges with any common distribution, their expected intersection size exceeds $(1+1/3600)m$. Consequently the fractional transversal number satisfies $\tau^*<3600k/(3601m)\le14400/3601$.
* **Corollary 9.** There are more than $(21/20)^m$ edges such that $|A\setminus B|>m/2$ for every ordered pair of distinct chosen edges. The paper gives a bound for general separation distances. The separation applies even when $\tau=3m+1$.

For a sequence with $k\to\infty$ and $\liminf\tau/k=\alpha>3/4$, take $m=\lfloor(\tau-1)/3\rfloor$. This gives $\limsup\tau^*\le10800/(3601\alpha)<14400/3601$. Compare the upper endpoint $(18+2\sqrt{51})/5$ in [Plasma AI's fractional restrictions](https://github.com/plasma-ai/erdos/blob/3a9c2e48d1d96fb54e1bc157b6ad85f916a11cf1/wiki/research/erdos_644/structural_reductions.md#fractional-restrictions). The parity family of [Fon-Der-Flaass, Kostochka and Woodall](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf) has $\tau=3m+1$ for $m\ge10$, illustrating why the fractional result leaves the integer question open.

The proof uses two responses in three tests to bound the intersections of four edges. A convex minimization then represents an edge distribution using pairs with different weights at their two ends. Averaging over triples gives the explicit margin. The rank extension uses disjoint private points **before** averaging so that repeated edges retain their original intersections. The separation result uses [pipage rounding](https://arxiv.org/abs/1307.2274).

## A necessary intersection pattern

The [six-page structural paper](structure.pdf) ([source](structure.tex)) uses a different approach. Write $k=4m$ with integer $m\ge1\,300\,000$. For every finite family with $P_7$ it proves the following statements.

* **Theorem 1.** If no two edges intersect in more than $11m/6$ and at most $3m$ points, then $\tau\le 3m+1$.
* **Corollary 5.** If $\tau=3m+2+h$ for an integer $h\ge0$, there are at least $\frac12\exp(h/60)$ pairs with intersection in that interval. All the selected edges are distinct. For any two of them $E,F$, even across different pairs, $|E\setminus F|> h/18$.

The proof of the theorem partitions the edges by large intersections. A closed path of one-point changes shows that at most two classes can have small intersection with a given edge. A single set meets both classes. After removing them, complementary halves of the given edge force a short list of possible answers, whereas entropy and concentration preclude such lists. The corollary applies the theorem to what remains after removing balls around a maximal collection of pairs.

This result does not improve the unrestricted coefficient in the first table. It constrains what a family exceeding the conjectured coefficient would have to contain. The cutoff on $m$ is a sufficient one.

## The refinement

[The 157/187 paper](refined.pdf) is self-contained. It follows the [original two papers](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/tree/c32f5556a439608a28340d6b37b1e0eadff7af47). It strengthens the integer bound for seven edges by at least one for every $k\ge1496$ relative to [Crick's bound](https://github.com/Keven-Crick/erdos-644-property-7-2-upper-bound), and for every $k\ge2338$ relative to the first paper. These are sufficient thresholds.

* **Sections 1–3** control the largest intersection of a triple with empty common intersection. Minimizing the middle intersection first among such triples with bounded maximum excludes a whole interval of pair sizes.
* **Sections 4–6** use three covers for the second reply and two orientations. The third cover is needed for the estimate $X<7$ in Corollary 7. The interval of forbidden sizes includes $(60,68]$ when the edge size is normalized to 187.
* **Sections 7–9** keep the replies from two cross tests. Their excesses have upper bounds whose average is at most $11/3$. Choose the better bound and use an adaptive cut with one ceiling and two floors. The three-colour lemma then yields integer blocks for four edges.

## The first seven-edge paper

Every time the proof uses a small set of points, an assumed counterexample supplies an edge missing the set. Thus if $s$ fixed edges have no common point, it is enough to place their transversal pairs inside $7-s$ small blocks. One more edge per block would leave at most seven edges with no transversal pair. The challenge is to arrange the blocks within the budget for every possible reply.

1. **Sections 1–3** scale an edge to size 25 and the budget to 21. Minimize the ordered intersection sizes of three edges with no common point. Repeat the argument under a restriction on the second entry.
2. **Sections 4–5** compare replies in two orientations, using a stronger second-reply estimate and three cross tests. Both minimizations force the second entry above $9.4$. The restricted one therefore excludes every pair intersection in $(8,9.4]$.
3. **Section 6** uses the nesting of two prescribed sets to obtain a triple with union size at most $42+2/3$.
4. **Sections 7–8** use three colours. A point in a double region has one possible colour. A private point has two options. Counting presences and absences turns the assignment into a matching problem with seven inequalities. The gap bounds the final reply and a parity argument gives integer blocks.

The construction builds on [Fon-Der-Flaass, Kostochka and Woodall](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf), [skyvegetable666](https://github.com/skyvegetable666/erdos-644-11-over-13/blob/main/PROOF.md), [Xiang](https://aixiv.online/abs/2612.03865), and especially the adaptive cross tests of [Keven Crick, v1.3.0](https://github.com/Keven-Crick/erdos-644-property-7-2-upper-bound). Crick's integer bound $\lceil37k/44\rceil$ can be stronger for small $k$. The first paper saves at least one point for every $k\ge2200$. Xiang's earlier coefficient $21/25$ concerns eight edges.

## Reproducing the checks

The arguments in the papers do not depend on these checks. These optional programs test separate steps. Reading the arguments is still necessary to verify the choice of edges, the quantified statements and how the steps fit together.

~~~sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B checks/run.py
~~~

Tested with Python 3.13.11 and 3.14.7, using z3-solver 5.5.0.0. Only the arithmetic scripts need Z3. After installation the checks run offline. Each script can also be run directly for details.

| Program | Expected checks |
|---|---|
| [covers.py](checks/covers.py) | Enumerate the allowed anchor incidences and all block options for every relevant pair, including the two orientations. 25 covers, 177 pairs, 286 assignments. |
| [reduction.py](checks/reduction.py) | 103 groups of rational linear implications through the gap. Test the consistency of each group of premises before looking for a counterexample. |
| [marking.py](checks/marking.py) | Six groups of rational checks for the nested sets, the union, the last query and all seven inequalities including rounding. |
| [colours.py](checks/colours.py) | For $1\le k\le6$, build actual blocks by matching and test the pairs directly. 32,062 trace profiles, 43,980 admissible assignments, 440,427 pairs. |
| [eight.py](checks/eight.py) | Integer residue classes, the exceptional five-block certificates, 420,225 Hall inequalities for $2\le k\le30$, and the convention examples. |

The expected last line is **All 5 checks passed. Detected 19 deliberate changes.** These negative controls include deleting a needed assignment, losing a private part of a contact and weakening a strict inequality. Counterexamples in a scalar relaxation need not be realizable hypergraphs.

To rebuild the PDFs with Tectonic (tested with 0.17.0), run

~~~sh
tectonic seven.tex
tectonic eight.tex
~~~

## Reproducing the refinement

Use the same virtual environment and dependency above. Run these commands from the repository root.

~~~sh
.venv/bin/python -I -B incidences.py
.venv/bin/python -I -B arithmetic.py
.venv/bin/python -I -B certificates.py
.venv/bin/python -I -B checks/colours.py
tectonic refined.tex
~~~

* [incidences.py](incidences.py) tests 26 covers, 189 pairs of membership types and 303 assignments. It detects six deliberate changes, including dropping a point from the second block of the third cover in Lemma 6.
* [arithmetic.py](arithmetic.py) verifies 163 implications with satisfiable premises and detects seven deliberate changes. The example $X=7$, $Y=2$, $w=5/12$ shows the role of the third cover in the relaxed scalar system. This is a separate arithmetic audit of the text.
* [certificates.py](certificates.py) independently verifies 421 rational certificates through Corollary 10 and tests two feasible control cases. It uses only Python's standard library. The certificate for each case is a nonnegative linear combination of the starting inequalities.
* [colours.py](checks/colours.py) is unchanged because Lemma 12 of the refinement and Lemma 11 of the first paper are identical. Its small instances complement the general proof by matching and parity.

## Reproducing the structural checks

[structure_checks.py](structure_checks.py) uses the Python standard library. The paper is self-contained. Run from the repository root with assertions enabled.

~~~sh
python3 -I -B structure_checks.py
tectonic structure.tex
~~~

The script checks 1,441,684 local covers at $m=6$, 59,986 in a fixed-seed large sample, 628,224 one-point exchanges and 15,414 hypergeometric distributions. It detects a missing copy and an unassigned private part by identifying uncovered pairs of incidence types. It also checks three deliberately false scalar comparisons. The small cases exercise individual steps of the proof, outside the range of Theorem 1.

## Reproducing the mean intersection checks

The proof is self-contained. Run the optional checks with the standard library of Python 3.10 or later, and use Tectonic to build the paper.

~~~sh
python3 -I -B energy_checks.py
tectonic energy.tex
~~~

The script tests 39 covers, 477 pairs of incidence types and 684 placements. It detects four deliberate deletions and checks the exponential bounds and polynomial identities using rational arithmetic. The last two tests cover 30,600 intersections with private extensions, 40,833 integer rank choices and 3,840 rounding cases with 7,524 steps, of which 3,011 have strictly negative quadratic coefficient. These examples test individual operations independently of the seven-edge condition.

## Contributions and status

Fernando Moreno Ruiz initiated and directed the investigation, suggested looking at natural systems and requested publication. OpenAI Codex (GPT-6 family) and AI subagents developed the arguments, wrote the papers and programs, ran the checks and performed adversarial reviews. The project used GPT-6.3 Astra, GPT-6.2 Astra and GPT-6.2 Sol among its models. A discussion of [nested plant–animal networks](https://pubmed.ncbi.nlm.nih.gov/12881488/) suggested asking which assignments can be interchanged. The three-colour lemma is purely combinatorial. In the structural paper, the question of what persists when one interaction changes suggested following a single exchange of points around a closed path. Two separate AI referees reviewed the main proof. The second also reviewed the packing corollary.

Claude Code agents using Opus 5.6 and 5.5 joined the exploratory discussions about products and local configurations for the mean intersection paper. The quantitative argument and the consequences for arbitrary rank and separation were checked by AI agents. These results are offered for scrutiny. No independent human review, formal verification of these papers or exhaustive priority check is claimed.
