# Two bounds for local scores and an obstruction to extraction

**Fernando Moreno Ruiz · 26 December 2026 · Partial results for Erdős problem 644**

[Read the paper (PDF)](scores.pdf) · [LaTeX source](scores.tex) · [Problem statement](https://erdosproblemaday.com/problem/644)

1. [Local scores](local-scores.md). For any fixed sample size $r\ge3$, the finite upper bound is $\lceil L(r)k/(1-L(r))\rceil+B(rd)-1$. The last term uses the total size of the largest $rd$ blocks for $d$ score coordinates. For classes admitting complete families and with $B(rd)=o(k)$ uniformly, the leading coefficient is exact. This gives $3/4$ at seven.
2. [Extraction](extraction.md). For every fixed positive tolerance below $1/4$, there are critical families approaching $3/4$ from below for which every subfamily with transversal number at least a fixed positive fraction of $k$ requires linear block cost. Even arbitrary finite menus are allowed. The example does not address extraction under a fixed positive excess above $3/4$.
3. [Linear thresholds](thresholds.md). A separate probability bound works for subexponentially many additive tests on individual vertices. Its detection criterion can also be expressed using fractional covers after deleting a sublinear number of vertices.

The first note uses the common-price argument of [Cinna Davis and OpenAI Codex](https://itsdavis.com/solved-conjectures/results/erdos-local-transversals/fixed-seven/). The [load parameter](https://arxiv.org/abs/2309.00213) comes from work on intersecting families. We make no priority claim. Neither question is settled for arbitrary uniform hypergraphs.

Fernando Moreno Ruiz directed this research. OpenAI Codex (GPT-6 family) and its agents developed and wrote the proofs and checked them in separate AI reviews. The proofs are written mathematics. We claim neither human peer review nor Lean verification for this paper. Run `tectonic scores.tex` to rebuild the PDF.
