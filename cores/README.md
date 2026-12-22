# Anchored almost-cores and fractional covers under $P_7$

**Fernando Moreno Ruiz · 22 December 2026 · Partial result for review**

[Paper](cores.pdf) · [LaTeX](cores.tex) · [Path checks](path_checks.py) · [Fractional checks](fractional_checks.py) · [Problem 644](https://erdosproblemaday.com/problem/644)

This paper combines, in one self-contained text, the [path bound](../addenda/path.pdf) and the [fractional-cover bound](../fractional/fractional.pdf) published earlier in this repository. The statements are unchanged; the second result is proved from the first.

We assume $P_7$: every subfamily of **at most seven** edges has a transversal of size at most two. Edges have size at most $k$ and $t=\tau$.

1. **Theorem 1 (anchored almost-cores).** Fix an edge $A$ of size $a$ and a disjoint set $T$ of size $t-1+c$. If every edge has at most $d$ points outside $A\cup T$, apart from points of degree at most $D$, and $d+s\le a$, then $t\le3(a+d+s)/4+c/2+5/4$, where $s=0$ when there are no such low-degree points and $s=\lceil(35k)^{1/3}\log(kD)\rceil+1$ otherwise. Plasma AI's anchored bound has $3d$ in place of $3d/4$.
2. **Theorem 3 (fractional covers).** For any fractional cover of weight $z$, $t\le k(4z-1)/8+9/8$, and $t\le((6k+5)(z-1)+3)/(4z-1)$ for $1\le z\le2$. Equality holds in the first bound for $\binom{[7m+2]}{4m+1}$, $m\ge1$.
3. **Corollary 5.** If $t\ge(3/4+\varepsilon)k$ then $\tau^*\ge7/4+2\varepsilon-9/(4k)$.

The unrestricted coefficient $157/187$ is unchanged, and both asymptotic questions of the problem remain open.

## Reproduction

Run in this directory with Python 3.10 or later. Both programs use only the standard library and exit with an error on failure.

~~~sh
python3 -I -B path_checks.py
python3 -I -B fractional_checks.py
~~~

Expected output with Python 3.14.7 (about one second and two minutes):

~~~text
Checked 2048 incidence pairs, 2011 Venn profiles and 4288 choices.
Checked 95664 cover implications and 104320 allocations.
Confirmed 4 negative controls.
Thresholds max n with P7 for C([n],k): k=3:5, k=4:6, k=5:9, k=6:10, k=7:12, k=8:13
Equality family C(9,5), C(16,9): P7 holds, C(17,9) fails, equality in (F) and (F+).
Checked 182080 rational grid points for the algebra of (F), (F+) and the corollary.
Confirmed 4 negative controls.
~~~

The programs are byte-identical to the copies in `addenda/` and `fractional/`. The proofs do not depend on them. The work was done by Claude Code agents and OpenAI Codex under Fernando Moreno Ruiz's direction, with several independent AI readings and no human refereeing or formal verification; details are in the paper.
