# Pencil-and-line certificates for coset families under P₇

**Fernando Moreno Ruiz · 26 December 2026 · Version 5.2 · Partial result on Erdős 644**

[Paper (PDF)](cosets.pdf) · [LaTeX](cosets.tex) · [Python checks](teorema_l_checks_v4.py) · [Full run](teorema_l_checks_v4_full.out)

Theorem 1 concerns a nonempty family consisting of **all** $k$-subsets with a prescribed sum of binary vector labels. Write $\rho$ for the dimension of the span of pairwise label differences. Assume $k\ge70$, $\rho\le k/13$, and condition (B). This condition requires a minimum-size set with the prescribed sum and the parity of $k$ whose complement contains three vertex-disjoint difference bases. Each basis is a set of $\rho$ disjoint pairs whose label differences form a basis.

If every seven or fewer edges can be hit by two points, then

$$
n\le\frac{7(k+\rho)+1}{4},\qquad \tau\le\left\lceil\frac{3k+2}{4}\right\rceil.
$$

For each such $k$ the bound on $\tau$ is attained over the whole stated class. This does not classify equality cases or determine the maximum at each fixed rank. The result requires the entire weight layer and condition (B). Both questions remain open for general families.

The paper compares earlier bounds and gives sources for the ingredients it uses, including [Plasma's notes](https://github.com/plasma-ai/erdos/tree/3a9c2e48d1d96fb54e1bc157b6ad85f916a11cf1/wiki/research/erdos_644) and the [complete-family example](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/f68ffe4219ac92bb4cdc1deabe90e2499305ba25/cores/cores.tex#L406).

Version 5.2 replaces the appeal to criterion (15) in Proposition 16(c) by a direct count using [Fano rigidity, Lemma 2](../fano/fano.pdf). The hypotheses and conclusions are unchanged. See [the formal supplement and its assumptions](../second-reading/README.md) and [version 5.1](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/019c676cd447314f26b15fbf5e8e4e6da3166a5c/cosets/cosets.pdf).

Version 5.1 clarifies that the constant-label observation about (B) and the minimum representative concerns the nonempty case. Theorem 1 already assumes this. See the [Lean load bounds and proof guide](../review-2026-12-26/cosets/README.md) and [original version 5](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/8fe246f3ae9f563ec87a366e42da72de3b3115da/cosets/cosets.pdf).

Version 5 makes the condition $\rho\le k$ explicit in Proposition 12. Theorem 1 already assumes the stronger $\rho\le k/13$. It also clarifies the load bound, the equality examples, the finite sweep and the comparison of sufficient criteria.

Rebuild with Tectonic and rerun the supplemental checks using Python 3 and the standard library.

```sh
tectonic cosets.tex
python3 -I -B teorema_l_checks_v4.py --full
```

The numerical checks retain their version 4 filename. The full run completed 17,652,116 checks with zero failures. These checks supplement the written proofs. Fernando Moreno Ruiz directed the project. Claude Opus 5.5 agents developed the manuscript and tests. OpenAI Codex (GPT-6 family) and its agents reviewed and corrected the manuscript for this edition and reran the checks. The Lean supplement proves selected steps. We claim neither full formal verification nor human peer review or priority.
