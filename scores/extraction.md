# An obstruction to extracting local-score subfamilies

Fernando Moreno Ruiz · Partial result on Erdős 644 · 26 December 2026

## Statement

Fix $0<\varepsilon,\delta<1/4$. There is $c=c(\varepsilon,\delta)>0$ such that, for every sufficiently large integer $k$, there is a $k$-uniform family $H$ on $n=\lceil7k/4\rceil-1$ points with $P_7$ and $\tau(H)\ge(3/4-\varepsilon)k$ with the following property.

Every subfamily $G\subseteq H$ with $\tau(G)\ge\delta k$ that admits the local-score representation in [the local-score theorem](local-scores.md) has $B(d)>ck$. Here $B(d)$ is the total size of the $d$ largest nonempty blocks. Finite menus of arbitrary cardinality are permitted for each subset of each block, with nonnegative vectors of dimension $d$ and only the zero option for the empty set. An unused point may be included in a singleton block.

The statement survives taking an edge-critical subfamily of $H$ that preserves $\tau(H)$. The construction establishes an obstruction to universal extraction. Its complete superfamily also has $P_7$ and a one-score representation. The construction approaches the coefficient $3/4$ from below.

## Random thinning

Use base-two logarithms throughout. Any seven $k$-sets on $n$ points have a two-point transversal. Since $7k>4n$, a vertex meets at least five of the edges, and any remaining two edges intersect because $n<2k$. This gives $P_7$ for every subfamily.

Set $g(x)=(1+x)\log(1+x)-x\log x$. For fixed $x>0$, Stirling's formula gives $2^{(g(x)+o(1))k}$ subsets of size $k$ in a set of size $\lfloor(1+x)k\rfloor$. Choose $0<b<g(\varepsilon/2)$ and retain each $k$-set independently with probability $2^{-bk}$. With probability tending to one, every $\lfloor(1+\varepsilon/2)k\rfloor$-set contains a retained edge. For a fixed set the probability of failure is at most $\exp(-2^{(g(\varepsilon/2)-b+o(1))k})$, and there are at most $2^n$ sets to test. Hence $\tau(H)\ge n-\lfloor(1+\varepsilon/2)k\rfloor+1\ge(3/4-\varepsilon)k$.

Choose $0<\gamma<1/4$ so that $g(\gamma)<\min(b/2,\delta/32)$. With probability tending to one, a fixed $\lfloor(1+\gamma)k\rfloor$-set contains no retained edge, since the expected number is $2^{(g(\gamma)-b+o(1))k}$. Its complement gives the strict upper bound $\tau(H)<3k/4$ for large $k$. From a hypothetical $G$ with $B(d)\le ck$ we construct a collection $\mathcal F$ with a short description and these properties.

1. Each member has between $k$ and $\lfloor(1+\gamma)k\rfloor$ points.
2. Each member contains an edge of $H$.
3. For each $D$ with $|D|\le\lfloor\delta k/4\rfloor$, some member is disjoint from $D$.

## Compressing the score menus

Take $c\le\min(\delta/16,\gamma/4)$. Drop coordinates with nonpositive threshold, normalize the positive thresholds to one, and cap each normalized entry at one. Nonnegativity preserves the representation under these changes. The remaining dimension, still denoted by $d$, is positive since the empty set contains no edge. The new $B(d)$ and each individual block size are at most $ck$. Put $\rho=\delta/8$, $\theta=\gamma/4$ and $\eta=\theta\rho/8$.

For a nonempty menu $A$, put $K=\operatorname{conv}(A\cup(-A))$. In its span, $K$ is the unit ball of a norm, unless $A=\{0\}$, which can be kept as is. There is an $\eta$-net of $A$ in this norm consisting of at most $(1+2/\eta)^d$ points of $A$. Take a maximal separated set and compare disjoint balls of radius $\eta/2$ with the ball of radius $1+\eta/2$. Round each retained coordinate down to a multiple of $\eta/n$. The rounded vector is dominated by the original it represents. Empty menus stay empty.

For $z\ge0$ whose coordinates sum to one, the compressed maximum of $z\cdot x$ is at least

$$
(1-\eta)\max_{x\in A}z\cdot x-\eta/n.
$$

The dual norm of $z$ on the span is the original maximum by nonnegativity, and rounding costs at most $\eta/n$ after taking the scalar product. The same lower estimate applies to a maximum over the permitted subsets of a whole block, including the empty subset.

Let $\mathcal F$ consist of all unions of local choices with total size at most $\lfloor(1+\gamma)k\rfloor$ and total compressed score at least one in every coordinate. Downward rounding and the representation of $G$ imply that each union contains an edge of $G$. This establishes properties 1 and 2.

## Preserving avoidance with the size bound

Fix $D$ as in property 3 and prohibit its points. Add a nonnegative coordinate $|V_i|-|X|$ to each option on $X\subseteq V_i\setminus D$. Apply the [rounding lemma](local-scores.md#rounding-after-block-deletions) in dimension $d+1$ to the target $(1,\ldots,1,n-(1+\gamma)k)$. Delete any at most $d$ blocks of total size $R\le ck$. If weights on the first $d$ coordinates all vanish, the empty choices meet the scalar requirement. Otherwise normalize those weights to a vector $z$ of sum one. We exhibit two choices on the remaining blocks.

**First choice.** Since $|D|+R<\delta k$, an edge of $G$ avoids $D$ and the deleted blocks. Its representation provides total original scalar score at least one at point cost at most $k$. Keeping the chosen subsets and maximizing within their compressed menus gives scalar score at least $1-2\eta$. The additional coordinate has sum at least $n-R-k$.

**Second choice.** In each remaining block let $h_i$ be the original maximum scalar score among choices avoiding $D$, and put $S=\sum_i h_i$. Order these blocks by decreasing $h_i/|V_i|$. The first prefix of total size at least $\delta k/4$ has size at most $\delta k/4+ck$. Its maxima sum to at least $\rho S$, from the weighted average and $n-R\le2k$. There is still an edge after prohibiting that prefix, since the total prohibited size is at most $\delta k/2+2ck<\delta k$. Thus $(1-\rho)S\ge1$. Maximizing over the compressed choices gives scalar score at least

$$
(1-\eta)S-\eta\ge(1-\eta)/(1-\rho)-\eta\ge1+\rho/2.
$$

Here $\eta\le\rho/8$ and $0<\rho<1/2$. The added coordinate is nonnegative.

Mix the second choice with weight $\theta$ and the first with weight $1-\theta$. The scalar score is at least $1-2\eta+\theta\rho/2\ge1$. The size-saving coordinate is at least $(1-\theta)(n-R-k)\ge n-(1+\gamma)k$, using $R\le\gamma k/4$, $n\le2k$, and $\theta=\gamma/4$. For any nonnegative weight on the last coordinate the scalar maximum dominates the mixture. The rounding lemma gives actual simultaneous choices. Their union avoids $D$ and lies in $\mathcal F$, giving property 3.

## Counting the compressed descriptions

Fix a collection satisfying properties 1 and 3. For $D$ uniformly random of size $\lfloor\delta k/4\rfloor$, a member avoids $D$ with probability at most $(1-k/n)^{\lfloor\delta k/4\rfloor}\le 2^{-\lfloor\delta k/4\rfloor}$. Hence $|\mathcal F|\ge 2^{\lfloor\delta k/4\rfloor}$.

Each member contains at most $2^{(g(\gamma)+o(1))k}$ candidate $k$-sets. A fixed $k$-set also has at most

$$
\sum_{j\le\gamma k}\binom{n-k}{j}\le 2^{(g(\gamma)+o(1))k}
$$

supersets of the allowed sizes, using $n-k\le k$ and binary entropy $H_2(\gamma)\le g(\gamma)$. Greedily deleting all conflicts after each choice yields at least $2^{(\delta/4-2g(\gamma)-o(1))k}$ members with disjoint lists of candidate $k$-sets. In particular there are at least $2^{\delta k/8}$ such members for large $k$. Each meets property 2 with probability at most $2^{(g(\gamma)-b+o(1))k}$, independently over these members. Thus the probability that the fixed collection satisfies property 2 is at most $2^{-2^{\delta k/8}}$.

A labeled partition takes $O(n\log n)$ bits. There are at most $n2^{ck}$ menus, each with at most $(1+2/\eta)^{ck}$ retained vectors with at most $ck$ entries of $O(\log(n/\eta))$ bits each. Use fixed-length lists with a presence indicator. The description determines $\mathcal F$. Choose $c$ small enough that $c(1+\log(1+2/\eta))<\delta/16$. For large $k$ the total description length is less than $2^{\delta k/16}$. The union bound over all descriptions shows that with probability tending to one none satisfies properties 1 through 3. Combining this with the initial thinning estimate proves the statement.

## Scope

The result permits menus of arbitrarily many local scores. It fixes $\varepsilon$ before choosing $c$ and gives no uniform claim as $\varepsilon$ tends to zero. A reduction that enlarges a family while preserving $P_7$, or one that uses a fixed positive excess above $3k/4$, is outside the obstruction.
