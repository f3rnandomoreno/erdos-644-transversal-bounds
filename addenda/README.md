# Two addenda on seven-edge transversals

**Fernando Moreno Ruiz · 22 December 2026 · Partial results for review**

[Guía ilustrada en español](guia.pdf) · [Problem 644](https://erdosproblemaday.com/problem/644) · [Earlier papers](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/tree/6a2b1a2188e53467eba0d47b5081f502b583eb6b)

A transversal meets every edge. Its minimum size is $\tau$. We assume $P_7$ throughout, meaning every subfamily of **at most seven** edges has a transversal of size at most two. The papers can be read separately.

## 1. Two adaptive queries for seven-edge transversals

[Paper](narrow.pdf) · [LaTeX with the 24 witnesses](narrow.tex) · [Exact checks](narrow_checks.py)

For a $k$-uniform family on $n\le15k/8$ points we obtain

$$
\tau\le\lceil 787k/1000\rceil+3.
$$

With one fixed edge, a nonadaptive assignment gives $\tau\le (2n+k)/6+3$. The new leading coefficient improves on this comparison when $1861/1000<n/k\le15/8$. The improvement at the right endpoint is $7/1500$. Rounding can obscure a difference at small $k$.

After inspecting the second reply we can discard the first. On the remaining branches, convex combinations of 24 explicit assignments suffice. Section 2 accounts for the auxiliary mass, query rounding and a single integral matching for all unassigned lines. The table in Section 6 can be verified by substitution.

For a different range and method see Plasma AI's [forbidden-distance bound (11)](https://github.com/plasma-ai/erdos/blob/3a9c2e48d1d96fb54e1bc157b6ad85f916a11cf1/wiki/research/erdos_644/forbidden_distances.md). Its [online avoidance obstruction](https://github.com/plasma-ai/erdos/blob/3a9c2e48d1d96fb54e1bc157b6ad85f916a11cf1/wiki/research/erdos_644/online_avoidance_barrier.md) concerns a different information constraint. Here the ground size is bounded and eight edges may be inspected to retain seven.

## 2. A path bound for anchored almost-cores

[Paper](path.pdf) · [LaTeX](path.tex) · [Finite checks](path_checks.py)

Let the family be finite with nonempty edges of size at most $k$. Fix an edge $A$ of size $a$ and a disjoint set $T$ of size $\tau-1+c$, where $c\ge0$. Split the exterior of $A\cup T$ into $R$ and $Z$. Each edge contains at most $d$ points of $R$. Points of $Z$ have degree at most $D$, with $D\ge1$. All these parameters are integers.

Set $s=0$ if $Z$ is empty and otherwise $s=\lceil(35k)^{1/3}\log(kD)\rceil+1$, with the natural logarithm. If $d+s\le a$, then

$$
\tau\le\theta+5/4,\qquad \theta=3(a+d+s)/4+c/2.
$$

If $a+d+s$ and $a-d-s$ are both multiples of four, $\tau\le\lceil\theta\rceil$. For $a=24$, $c=s=0$, $d=4$ the bound is 21, compared with 30 from [Plasma AI, Almost cores, (13)](https://github.com/plasma-ai/erdos/blob/3a9c2e48d1d96fb54e1bc157b6ad85f916a11cf1/wiki/research/erdos_644/almost_cores.md). The earlier estimate allows all $d$. Our local version concerns the first three queries of a **single admissible partition**. The final row closes two stars with one set of at most $k$ low-degree points.

The existence of a suitable core is a separate question. Neither paper improves the [unrestricted coefficient 157/187](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/114c7c3415476bfe00dfa7b6755e1f1cde2ed68e/refined.pdf). Both the asymptotic three-quarter question and the general fixed-$r$ limit question remain open here.

## Reproduction

Run in this directory with Python 3.10 or later. Both mathematical checks use only the standard library, run offline and exit with an error on failure. Keep the LaTeX source beside the first program. It reads the witness cells directly and checks specific wording for the region order and prescriptions.

~~~sh
python3 -I -B narrow_checks.py
python3 -I -B path_checks.py
~~~

Expected output with Python 3.13.11 and 3.14.7 follows.

~~~text
Verified 21 label pairs, 3 pair breakpoints, 24 witnesses and 4000 rounding tests.
Rejected 4 deliberate changes.
Checked 2048 incidence pairs, 2011 Venn profiles and 4288 choices.
Checked 95664 cover implications and 104320 allocations.
Confirmed 4 negative controls.
~~~

The first program checks the printed witnesses, including the distribution of the triple intersection. The second enumerates exterior profiles up to permutation of points for budgets 0 through 4, then checks the compression step and integer allocations on finite ranges. The general proofs, including interpolation, Hall's theorem and the greedy argument, are in the papers.

To rebuild the papers with Tectonic 0.17.0, use the commands below. The first run may fetch TeX resources. The optional [Spanish handout source](guide.py) uses ReportLab 4.4.9 and local fonts listed in its docstring. Its PDF is included for readers without these fonts.

~~~sh
tectonic narrow.tex
tectonic path.tex
python3 guide.py
~~~

The [SHA-256 manifest](SHA256SUMS) covers the distributed files except the manifest itself. Before rebuilding, run `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux. A fresh PDF may have different build metadata.

## Contributions and status

Fernando Moreno Ruiz initiated and directed the project. Claude Code agents using Opus 5.5 developed the two-query method and the path strategy and tested their initial versions. OpenAI Codex and AI subagents derived and checked the 24-witness reduction, explicit discrete bound, refined allocation and simultaneous treatment of the two exterior sets. Codex prepared the papers, checks and handout. These addenda are separate from the previous submissions. AI review and finite checks do not constitute human peer review, formal verification or a comprehensive priority search.
