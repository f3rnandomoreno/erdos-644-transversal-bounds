# Linear tests and fractional covers after deletions

Fernando Moreno Ruiz · Companion to the local-score bound · 26 December 2026

## A bound for many linear tests

Let $H$ be a nonempty finite $k$-uniform family, $k\ge1$, with transversal number $\ell+1$. Choose a random subset $U$ by retaining each vertex independently with probability $p\in(0,1)$. For nonnegative vertex weights $w$, let $b(w)=\min_{E\in H}w(E)$. A strict inequality $w(U)<b(w)$ certifies that $U$ contains no edge. Define $M_p(H)$ as the maximum probability of this event over $w$. Only finitely many events are possible.

**Proposition.** If $\ell>k(1-p)/p$, then $M_p(H)\le e^{-I}$, where

$$
I=k\log\frac{k}{p(k+\ell)}+\ell\log\frac{\ell}{(1-p)(k+\ell)}.
$$

Here logarithms are natural. Suppose $b(w)>0$, since otherwise the event is empty. Sort weights in decreasing order. An edge avoids the first $\ell$ points, so there are at least $k+\ell$ points and the next $k$ weights sum to at least $b(w)$. Discard the tail beyond this list, cap the first $\ell$ at the next weight $a>0$ and divide by $a$. This gives $\ell$ ones followed by $k$ numbers in $[0,1]$ summing to $s\le k$. The event implies that the selected sum $Y$ after this operation is less than $s$.

For $\lambda>0$ put $A=1-p+p e^{-\lambda}$. By convexity, $\log(1-p+p e^{-\lambda u})\le u\log A$ on $[0,1]$. Independence and Markov's inequality give

$$
\Pr(Y<s)\le e^{\lambda s}A^{\ell+s}\le e^{\lambda k}A^{\ell+k}.
$$

The last step uses $e^\lambda A\ge1$. Take $\lambda=\log(p\ell/((1-p)k))$ to obtain the proposition.

For fixed $r\ge3$ use $p=1-L(r)$ from [the local-score theorem](local-scores.md). Assign an independent omission mask to every vertex using the equalized law. For each of the $r$ positions, vertices allowed there have the law of $U$. Every pair of vertices is jointly omitted somewhere. If $P_r$ holds, at least one position contains no edge. Thus $U$ is edge-free with probability at least $1/r$.

Suppose containment of an edge is characterized by the conjunction of $d$ nonnegative linear threshold inequalities on vertex indicators. Each threshold is at most the corresponding $b(w)$. A union bound gives $1/r\le d M_p(H)$. Consequently $I\le\log(rd)$ in the range of the proposition. For $\ell/k\ge(1-p)/p+\varepsilon$ with fixed $\varepsilon>0$, $I/k$ is bounded away from zero. It vanishes at the boundary $(1-p)/p$ and its derivative at $x=\ell/k$ is $\log(x/((1-p)(1+x)))>0$ above that boundary. Hence $\log d=o(k)$ uniformly gives the sharp limiting coefficient $L(r)/(1-L(r))$ in this class when the complete examples are included. In particular at seven the coefficient is $3/4$.

## What detection by one test means

For a sequence of finite nonempty families of nonempty edges of size **at most** $k$, as $k\to\infty$ and for fixed $0<p<1$, the following are equivalent.

1. $M_p(H)\ge\exp(-o(k))$.
2. There are sets $D$ of $o(k)$ vertices such that the edges avoiding $D$ have a fractional cover of total weight at most $1/p+o(1)$.

A fractional cover is a nonnegative weighting giving each edge weight at least one. The empty family has cover weight zero. This equivalence does not need the local transversal hypothesis.

**Necessity.** Otherwise along a subsequence some $\delta>0$ exists such that after deleting at most $\delta k$ vertices every residual family has fractional cover number greater than $z=1/p+\delta$. This follows by minimizing the maximum of $|D|/k$ and the positive part of the excess of the residual cover number over $1/p$.

For any test of positive threshold, normalize its minimum edge weight to one. Cap each weight at $a=z/\lfloor\delta k\rfloor$. The capped total $W$ is at least $z$. Indeed, either at least $\lfloor\delta k\rfloor$ entries were cut or, after deleting the cut vertices, the remaining weights cover the residual edges. Detection implies a capped sum below one. Applying the same convexity bound after division by $a$ gives probability at most

$$
\exp\big((\lambda+W\log(1-p+p e^{-\lambda}))/a\big).
$$

Replace $W$ by $z$ to increase the bound weakly. The numerator is zero at $\lambda=0$ and its derivative there is $-p\delta$. A fixed positive $\lambda$ thus gives an exponentially small bound, a contradiction.

**Sufficiency.** If the residual family is empty, the indicator of $D$ detects the event that $U$ misses $D$, of probability $(1-p)^{|D|}$. Otherwise take a residual cover of weight at most $1/p+\eta$, where $\eta\to0$ and $\eta\ge k^{-1/3}$. Off $D$ discard entries below $\eta/k$ and divide those retained by $1-\eta$. Each edge lost at most $\eta$ before division. The new cover has weight at most $1/p+C_0\eta$ for a fixed constant $C_0$ and support $S$ of size $O(k/\eta)$. Give each point of $D$ weight one, so the resulting threshold is at least one.

Condition on $U$ missing $D$. On $S$, compare inclusion probability $p$ with $q=p-A_0\eta$, where $A_0$ is fixed large enough that $q(1/p+C_0\eta)\le1-\eta$ for large $k$. Under $q$, Markov's inequality gives probability at least $\eta$ of weight below one. The likelihood ratio $Z$ of the $q$-law to the $p$-law satisfies

$$
\mathbb E_p Z^2=\left(1+\frac{(p-q)^2}{p(1-p)}\right)^{|S|}\le \exp(O(k\eta)).
$$

Cauchy–Schwarz gives probability under $p$ at least $\eta^2\exp(-O(k\eta))$. Multiplication by $(1-p)^{|D|}$ proves the assertion.

Without $P_r$, even a large mass of edge-free sets does not guarantee such a test. For $k$ disjoint edges of size $k$, the edge-free mass is $(1-p^k)^k\to1$, while deleting $o(k)$ vertices leaves at least $k-o(k)$ disjoint edges, ruling out condition 2. Neither result proves the conjecture for unrestricted families.
