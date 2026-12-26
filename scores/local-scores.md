# A fixed-sample limit for local-score families

Fernando Moreno Ruiz · Partial result on Erdős 644 · 26 December 2026

## Statement

For a fixed integer $r\ge3$, let $L=L(r)$ be the minimum of $\max_{a\in[r]}\Pr(a\in S)$ over probability laws on nonempty subsets of $[r]$ with pairwise intersecting support. Compactness gives a minimum. The uniform law on the three pairs of a three-element set shows that $0<L\le2/3$. This is the parameter studied by [Hall, Horsley and Stinson](https://arxiv.org/abs/2309.00213). Set $C=L/(1-L)$.

Let $k$ be a positive integer and let $H$ be a finite family of nonempty sets of size at most $k$ on a finite ground set $V$. Write $P_r$ for the property that any subfamily of at most $r$ edges has a transversal of size at most two, and write $\tau(H)$ for the minimum size of a transversal of $H$. Suppose $H$ has $P_r$. Partition $V$ into blocks $V_i$. Each $X\subseteq V_i$ has a score $f_i(X)\in\mathbb R^d_{\ge0}$ with $f_i(\varnothing)=0$ and $d\ge1$. Suppose that there is a threshold vector $b$ such that, for every $U\subseteq V$,

$$
U\text{ contains an edge of }H\iff
\exists X_i\subseteq U\cap V_i\quad \sum_i f_i(X_i)\ge b.
$$

All vector inequalities are coordinatewise. Let $B(t)$ be the sum of the sizes of the $t$ largest blocks, or of all blocks if there are fewer than $t$. If $V$ is nonempty, then

$$
\boxed{\tau(H)\le \lceil Ck\rceil+B(rd)-1.} \tag{1}
$$

The result also permits a finite menu of scores for each subset, with a single score chosen from the menu and with zero as the sole option for the empty subset. A nonempty subset may have an empty menu. Such a subset is excluded from all choices and maxima. Choices are separate for each block and position.

If the complete families are allowed and $B(rd)=o(k)$ uniformly over the model, the normalized extremal value tends to $C$. Indeed, take all $k$-subsets of a set of size $n=\lceil k/(1-L)\rceil-1$. If $r$ edges, with repetitions allowed, have no transversal of size at most two, the omission sets of the vertices form a nonempty pairwise intersecting support. A uniformly random vertex gives each position omission probability $(n-k)/n<L$, contrary to the definition of $L$. The transversal number is $n-k+1=\lceil Ck\rceil$. Singleton blocks and one cardinality score represent this family. For $r=7$, the Fano plane gives $L(7)=3/7$ together with the lower bound of Hall, Kelly and Tian as stated in [Hall, Horsley and Stinson, Theorem 1.1](https://arxiv.org/pdf/2309.00213#page=2), so $C=3/4$. Alternatively, a mask of size at most two forces some point to have probability at least $1/2$ by intersection. Otherwise the expected mask size is at least three, giving $L\ge 3/7$. The seven masks $123,145,167,246,257,347,356$ attain equality.

## Rounding after block deletions

Let $A_i\subset\mathbb R^q_{\ge0}$ be finite and nonempty for $1\le i\le n$, and let $z\in\mathbb R^q$. Suppose that, for every weight vector $\lambda$ in the probability simplex $\Delta^{q-1}$ and every $J\subseteq[n]$ with $|J|\le q-1$,

$$
\sum_{i\notin J}\max_{x\in A_i}\lambda\cdot x\ge\lambda\cdot z. \tag{2}
$$

Then there are choices $x_i\in A_i$ with $\sum_i x_i\ge z$.

**Proof.** Perturb the scalar values $\lambda\cdot x$ by independent constants $c_{ix}\in(-\epsilon,\epsilon)$ chosen generically. No point of the simplex can now give ties in $q$ different blocks. Indeed, for any fixed selection of one pair in each of $q$ blocks, the vector of their $q$ constant differences would have to belong to an affine image of a space of dimension at most $q-1$. There are finitely many selections and the map from the constants to these differences is surjective.

Let $g_i$ be the gap between the largest and second-largest perturbed values in block $i$, and put $g_i=1$ for a singleton. By compactness, choose $0<\eta<1$ so that at most $q-1$ blocks have $g_i<\eta$ at any $\lambda$. Writing $x_i$ for a perturbed maximizer, the map

$$
y(\lambda)=\sum_i\min\{1,g_i(\lambda)/\eta\}\,x_i(\lambda)
$$

is continuous, since the contribution of a tied block vanishes at a tie. Use (2) outside the at most $q-1$ blocks with small gap, and nonnegativity in those blocks, to obtain $\lambda\cdot y\ge\lambda\cdot z-2n\epsilon$.

There is a $\lambda$ with $y(\lambda)\ge z-2n\epsilon\mathbf1$. Otherwise the positive part of $z-2n\epsilon\mathbf1-y(\lambda)$, normalized to sum to one, is a continuous self-map of the simplex. At a Brouwer fixed point, every positive coordinate of $\lambda$ has a strict deficit, contradicting the preceding scalar inequality. The selected maximizers dominate $y$ coordinatewise. Letting $\epsilon$ tend to zero and taking a subsequence with the same choices completes the proof.

The allowance of $q-1$ deletions is necessary in this general rounding lemma. For $q\ge2$, take $q-1$ blocks with options $0,e_1,\ldots,e_q$ and target $z=\mathbf1/q$. After at most $q-2$ deletions at least one block survives and (2) holds. Every integral selection nevertheless leaves a coordinate at zero.

## Proof of (1)

Equalize all omission probabilities to $L$. If $p_a=\Pr(a\in S)$, add $a$ when it is absent with probability $(L-p_a)/(1-p_a)$. Enlargement preserves pairwise intersection of the support. Use this same law in every block.

In block $i$ allow successively chosen disjoint sets $E_h\subseteq V_i$ and omission masks $S_h$ from the support. Position $a$ receives the first $E_h$ for which $a\notin S_h$. A position with no such choice receives the empty set. It suffices to use finite sequences of nonempty choices, with empty choices possibly interspersed. Let $A_i$ be the finite set of resulting arrays of $r$ score vectors, of dimension $q=rd$. Each used vertex is absent at least in the positions indicated by its own mask. Any two used vertices, even in different blocks, are jointly absent in some position. Unused vertices are always absent. Thus choices with sum dominating $z=(b,\ldots,b)$ give $r$ edges with no transversal of size at most two, contradicting $P_r$.

Suppose $\tau\ge\lceil Ck\rceil+B(q)$. To prove (2), delete any $q-1$ or fewer blocks and take any nonnegative weights $\lambda=(\lambda_1,\ldots,\lambda_r)$, where $\lambda_a\in\mathbb R^d_{\ge0}$. Let $R$ be the number of deleted vertices, $m$ the largest remaining block size, $T=\tau-1-R$, and $w=\sum_a\lambda_a$. Some blocks remain since $\tau\le|V|$. We have $T-m+1\ge Ck$. Deleting at most $T$ additional points leaves an edge, hence a choice of sets with total size at most $k$ and total score at least $b$.

Following [Davis and Codex's common-price argument](https://itsdavis.com/solved-conjectures/results/erdos-local-transversals/fixed-seven/#choosing-a-common-price), write $A_i(X)$ for the menu of a subset $X$ (a singleton in the original model). In the remaining blocks put $u_i(X)=\max_{v\in A_i(X)}w\cdot v$ for available subsets. Define

$$
D_i(p)=\min_{Y\subseteq V_i}
 \left[p|Y|+\max_{X\subseteq V_i\setminus Y}
 \big(u_i(X)-Cp|X|\big)\right],\qquad p\ge0.
$$

There is a common $p$ with $\sum_i D_i(p)\ge w\cdot b$. If at $p=0$ some minimizing tuple deletes at most $T$ points, use a surviving edge. Otherwise take the first price where such a tuple exists. The functions are continuous and piecewise linear, the option sets are finite, and at sufficiently large prices only the empty deletion minimizes. At the first price there is also a minimizing tuple that deletes more than $T$ points, by taking a limit from below. Change one block at a time between the two minimizing tuples. When the total crosses $T$ it attains some $s\in[T-m+1,T]$. A surviving edge gives $\sum_i D_i(p)\ge ps+w\cdot b-Cpk\ge w\cdot b$.

In each remaining block choose $E_h$ that maximizes the inner term after deleting all earlier choices. If the empty set maximizes, use it thereafter. With $e_h=|E_h|$,

$$
u_i(E_h)\ge D_i(p)+Cp e_h-p\sum_{j<h}e_j.
$$

Draw masks independently from the equalized law. For each position $a$, its first choice has probabilities $\alpha_h=(1-L)L^{h-1}$. The expected weighted score in block $i$ is

$$
\sum_{h\ge1}\alpha_h u_i(E_h)
\ge D_i(p)+p\sum_{j\ge1}e_j\left(C\alpha_j-\sum_{h>j}\alpha_h\right)=D_i(p),
$$

since $C\alpha_j=L^j$. The sequence of sizes has finite support. No independence between different positions is required. With menus, maximize $w\cdot x$ over the available vectors for each chosen set, fixing a maximizing vector before the masks are drawn. Summing the maxima over the remaining blocks establishes (2). The rounding lemma gives the contradiction.

## Scope

At seven positions, the reserve in the earlier [local-score theorem of Cinna Davis and OpenAI Codex](https://itsdavis.com/solved-conjectures/results/erdos-local-transversals/fixed-seven/) is $B(7d\lceil7d/4\rceil+1)$. The geometric omission law handles every fixed $r$, and the rounding above gives $B(rd)$ with the integer adjustment in (1). For example, bounded blocks and $d=\lfloor k^{2/3}\rfloor$ are allowed. Deleting $s$ vertices and restricting to edges avoiding them adds at most $s$ to the upper bound when the remaining family has the required representation.

A representation with $B(rd)=o(k)$ cannot describe a family with fixed positive linear excess over $Ck$. The canonical description by singleton blocks uses one coordinate for each minimal transversal, testing that the chosen set meets it. This works because an edge-free set has a transversal as its complement. The number of coordinates in this description can be exponential. The result neither assumes nor establishes the existence of a low-cost representation for arbitrary extremal families. See also the [large-sample theorem](https://itsdavis.com/solved-conjectures/results/erdos-local-transversals/growing/) and [block-profile convergence](https://erdosproblems.ai/wiki/research/erdos_644/block_profile_convergence) for distinct restricted regimes.
