# Integral and fractional transversals under $P_7$

**Fernando Moreno Ruiz · 22 December 2026 · Partial result for review**

[Paper](fractional.pdf) · [LaTeX](fractional.tex) · [Finite checks](fractional_checks.py) · [Problem 644](https://erdosproblemaday.com/problem/644)

We assume $P_7$: every subfamily of **at most seven** edges has a transversal of size at most two. Edges have size at most $k$, $t=\tau$ is the transversal number and $z$ is the weight of **any** fractional cover. Then

$$
t\le\frac{k(4z-1)}8+\frac98,
\qquad\text{and for }1\le z\le2\qquad
t\le\frac{(6k+5)(z-1)+3}{4z-1}.
$$

For $z\ge2$ the second bound reads $t\le(3kz+8)/7$. The constant $9/8$ is attained by $\binom{[7m+2]}{4m+1}$ for every $m\ge1$, which has $P_7$, $t=3m+2$ and $\tau^*=(7m+2)/(4m+1)$.

Compared with [Plasma AI's bound $t\le k(z-1)+1$](https://github.com/plasma-ai/erdos/blob/3a9c2e48d1d96fb54e1bc157b6ad85f916a11cf1/wiki/research/erdos_644/structural_reductions.md), the slope in $z$ drops from $1$ to $1/2$. Hence a family with $t\ge(3/4+\varepsilon)k$ must have $\tau^*\ge7/4+2\varepsilon-9/(4k)$. The proof applies the [path bound for anchored almost-cores](../addenda/path.pdf): a cheap fractional cover produces a core whose exterior is small for every edge simultaneously.

This does not improve the unrestricted coefficient $157/187$ and leaves both asymptotic questions of the problem open. An upper bound on $\tau^*$ below $1443/748$ for families with $P_7$ and $t\ge3k/4$ would improve that coefficient; none is known.

## Reproduction

Run in this directory with Python 3.10 or later. The program uses only the standard library and exits with an error on failure. It takes about two minutes.

~~~sh
python3 -I -B fractional_checks.py
~~~

Expected output with Python 3.14.7:

~~~text
Thresholds max n with P7 for C([n],k): k=3:5, k=4:6, k=5:9, k=6:10, k=7:12, k=8:13
Equality family C(9,5), C(16,9): P7 holds, C(17,9) fails, equality in (F) and (F+).
Checked 182080 rational grid points for the algebra of (F), (F+) and the corollary.
Confirmed 4 negative controls.
~~~

The general proofs are in the paper and do not depend on the program. The result arose from work by Claude Code agents and OpenAI Codex under Fernando Moreno Ruiz's direction, with four independent AI readings and no human refereeing or formal verification. Details are in the paper.
