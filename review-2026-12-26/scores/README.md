# A second check of the rounding lemma and its applications

[Paper](../../scores/scores.pdf) · [Source](../../scores/scores.tex) · [Submission eykr3f](https://erdosproblemaday.com/submission/eykr3f) · [Partial Lean proof](Rounding.lean)

This is an independent AI-assisted reading of Fernando Moreno Ruiz's *Local scores and linear tests for two-point transversals*, at revision `8fe246f3ae9f563ec87a366e42da72de3b3115da`. OpenAI Codex wrote this check and the Lean file. This is a mathematical review by AI, with no claim of human peer review or priority.

**Verdict.** I find the rounding argument valid, including the loss of exactly $q-1$ blocks in the hypothesis. The two applications use different dimensions. The local-score bound uses $q=rd$, while the extraction argument uses $q=d+1$ after adding a size coordinate. The conclusions of §§1–3 hold with the stated restrictions. In particular, the extraction example concerns subfamilies with a fixed positive fraction of $k$ as transversal number. It gives no family with a fixed linear excess over $3k/4$. The unrestricted questions in Erdős 644 remain open in this work.

## 1. Rounding after deletions

[Source, lines 49–71](../../scores/scores.tex#L49-L71). Let $q\ge1$, let $A_1,\ldots,A_n$ be finite nonempty menus of nonnegative real $q$-vectors and let $z\in\mathbb R^q$. Write $\Delta$ for the simplex of nonnegative $q$-vectors of sum one. Assume

$$
\forall w\in\Delta\quad \forall J\subseteq[n],\quad
|J|<q\ \Longrightarrow\
\sum_{i\notin J}\max_{x\in A_i} w\cdot x\ge w\cdot z.
$$

The set $J$ may depend on $w$. The conclusion is a **single tuple** $x_i\in A_i$ with $\sum_i x_i\ge z$ coordinatewise. We give details of the quantifier changes.

### Small perturbations with a uniform gap

Fix $\epsilon>0$. Give each option in each block its own constant $c_{ix}$ with $|c_{ix}|<\epsilon/2$. Let $s_{ix}(w)=w\cdot x+c_{ix}$. For a fixed list of $q$ distinct blocks and two distinct options $x_i,u_i$ in each of them, simultaneous equalities would require

$$
(c_{ix_i}-c_{iu_i})_i=(w\cdot(u_i-x_i))_i.
$$

The linear map from the full space of constants to the left side is onto $\mathbb R^q$ because the pairs involve disjoint variables. On the right, the affine hull of $\Delta$ has dimension $q-1$. Its image lies in a proper affine subspace, even if some differences vanish or are linearly dependent. The inverse image of that subspace under the surjective map is a proper affine subspace of the full space of constants. Each such subspace has measure zero. The finite union over all lists misses some point of the open box. This uses surjectivity on the full space, with the box restriction imposed only at the end. Fix these constants **before** choosing $w$.

Write $g_i$ for the gap between the top two values, counting multiplicity, and use $g_i=1$ for a singleton. The second value is the maximum over unordered pairs of the smaller of the two values. Hence every $g_i$ is continuous. For each set $I$ of $q$ blocks the function $\max_{i\in I} g_i$ is strictly positive on the compact simplex. Take $0<\eta<1$ below the minimum of all these positive minima. If $n<q$, any such $\eta$ works. Thus at every $w$ the exceptional set $J(w)=\{i:g_i(w)<\eta\}$ has fewer than $q$ blocks. For $q=1$ the simplex is a point and there are no exceptional blocks. The gap may depend on $\epsilon$.

### Continuity, scalar loss and the fixed point

Choose any perturbed maximizer $x_i(w)$ and put $y_i(w)=\min(1,g_i(w)/\eta)x_i(w)$. Where the maximizer is unique it is locally constant. At a tie the scalar factor tends to zero and the possible vectors form a bounded set. This proves continuity including the boundary of the simplex. The Lean proof below uses an alternative continuous formula

$$
y_i(w)=\sum_{x\in A_i}x\prod_{u\in A_i\setminus\{x\}}
\min\!\left(1,\max\!\left(0,\frac{s_{ix}(w)-s_{iu}(w)}{\eta}\right)\right).
$$

Only a unique winner can contribute. Its factor is between zero and one and equals one outside $J(w)$. Either formula gives $0\le y_i(w)\le x_i(w)$. Outside $J(w)$ we have $w\cdot y_i(w)\ge\max_x w\cdot x-\epsilon$ by comparing two perturbations of size at most $\epsilon/2$. Apply the hypothesis with this particular $J(w)$. Since all other contributions are nonnegative, $Y=\sum_i y_i$ satisfies

$$
w\cdot Y(w)\ge w\cdot z-n\epsilon=w\cdot z',\qquad
z'=z-n\epsilon\mathbf1.
$$

The paper uses twice the perturbation radius and twice this error, with the same conclusion. If $Y(w)\ge z'$ fails everywhere, $d_a(w)=\max(0,z'_a-Y_a(w))$ has positive sum at every $w$. The map $w\mapsto d(w)/\sum_a d_a(w)$ is a continuous self-map of the nonempty compact convex simplex. Brouwer's fixed-point theorem supplies a fixed point. At this point

$$
w\cdot(z'-Y(w))=\frac{\sum_a d_a(w)^2}{\sum_a d_a(w)}>0,
$$

contradicting the scalar estimate. Therefore some $w$ works in all coordinates, and its actual chosen vectors dominate $Y(w)$.

If every integral tuple failed, the minimum over the finite nonempty product of menus of the largest coordinate deficit would be strictly positive, say $h$. Taking $\epsilon=h/(n+1)$ contradicts the preceding conclusion. No limiting choice of perturbations or of maximizing weights is required. If $n<q$, deleting every block already forces $z\le0$ by the unit weights.

**Sharpness of the deletion count.** For $q\ge2$, take $q-1$ copies of $\{0,e_1,\ldots,e_q\}$ and $z=\mathbf1/q$. After at most $q-2$ deletions one surviving block contributes $\max_a w_a\ge1/q$. Each tuple leaves some coordinate zero.

### What Lean checks

In [Rounding.lean](Rounding.lean), each option has a finite index in a type $X_i$ and a vector $v_i(x)$. The predicate `Deletions` asks for a tuple attaining at least the required scalar value on the undeleted blocks. This is equivalent to the maxima formulation by independent finite maximization. The predicate `Rounding` states the full implication for the given menus and every target.

The theorem `ScoresReview.rounding` takes **two explicit inputs**. `SimplexFixedPoint` is Brouwer on this simplex. `Separation` is the uniform gap assertion proved above for arbitrarily small perturbations. Neither is proved in the Lean file. Conditional on these inputs, `smoothing` proves continuity, domination and the scalar approximation outside the exceptional blocks. `clearDeficits` proves the normalized-deficit argument. `approximate` combines them with the deletion hypothesis and `rounding` removes the error by finiteness. The applications below are written proofs.

To reproduce with Lean 4.36.0, use the [pinned Mathlib environment](../../cores-lean/lake-manifest.json) from the root of this repository.

```sh
cd cores-lean
lake exe cache get
lake env lean ../review-2026-12-26/scores/Rounding.lean
```

All four `#print axioms` reports list only `propext`, `Classical.choice` and `Quot.sound`. The two inputs remain arguments of the theorem regardless of this output.

## 2. Checking the local-score bound in §1

[Statement](../../scores/scores.tex#L28-L47) · [Application of rounding](../../scores/scores.tex#L73-L110)

**Load and the complete examples.** The admissible laws are a finite union of closed probability simplexes, one per intersecting support. Every mask is nonempty, so the largest marginal is at least $1/r$. The uniform law on the three pairs of a triple gives $L\le2/3$. Thus $C=L/(1-L)$ is positive and finite.

For $r=7$, if a support mask $T$ has size at most two, every draw meets $T$ and $\sum_{a\in T}\Pr(a\in S)\ge1$. Some marginal is at least $1/2$. Otherwise the sum of all seven marginals is at least three. In both cases the maximum is at least $3/7$. For equality take the uniform law on

$$
123,\quad145,\quad167,\quad246,\quad257,\quad347,\quad356.
$$

Each label occurs three times, and the 21 within-triple pairs are all distinct. For each triple, the other two occurrences of each of its three labels belong to six different triples. Thus it meets every other triple. This proves $L(7)=3/7$ and $C=3/4$ independently of any general lower bound.

For $N=\lceil k/(1-L)\rceil-1$ one has $k\le N<k/(1-L)$. In a bad list of $r$ edges, each vertex must be omitted somewhere and any two vertices must be jointly omitted somewhere. A uniform vertex of the complete $k$-uniform family gives an intersecting mask law with every marginal $(N-k)/N<L$, impossible. A shorter nonempty bad list can be padded with repetitions. The transversal number is $N-k+1=\lceil Ck\rceil$.

**Why the block arrays give a contradiction.** Enlarge each mask of a minimizing law by including each missing label $a$ with probability $(L-p_a)/(1-p_a)$, where $p_a$ is its original marginal. The denominator is positive and the new marginal is $L$. Every enlarged mask contains an old mask. Use the same intersecting support in all blocks.

In each block an option is an array of $r$ score vectors from the first available disjoint pieces, as in the paper. There are finitely many arrays because each position uses one of finitely many scores, including zero. Unused vertices are always absent. A used vertex cannot occur in any other piece and is absent on its own mask. Thus each pair of vertices is missing together in at least one position, including pairs in the same piece. If the total array reaches the target, the union of pieces at each position contains an actual edge by the representation. Choosing such edges only increases omissions. The resulting list contradicts $P_r$.

**Budget and common price.** Suppose $\tau\ge\lceil Ck\rceil+B(q)$ with $q=rd$. Delete any $|J|<q$ blocks of total size $R$. Some block remains since $\tau\le|V|$ and $Ck>0$. With largest remaining size $m$ one has $R+m\le B(q)$, whence

$$
T=\tau-1-R,\qquad T-m+1\ge\lceil Ck\rceil.
$$

Every additional deletion of at most $T$ points leaves an edge. Apply the representation **to that edge itself** to get options of total size at most $k$ and score at least $b$. Deleted blocks contribute zero. This also covers menus with unavailable subsets.

Fix simplex weights split into rows $\lambda_a$, put $w=\sum_a\lambda_a$ and write $u_i(X)$ for the maximum $w$-score of an available subset $X$. For each deletion tuple on the remaining blocks the price objective is a sum of continuous finite maxima of affine functions. Its minimizing price set is closed in $[0,\infty)$ by comparison with finitely many tuples. For sufficiently large price $p$ every nonempty available choice has $u_i(X)-Cp|X|<0$, so only the empty deletion minimizes. The prices admitting a minimizing tuple of total deletion size $\le T$ form a nonempty closed set and have a least element.

At price zero a feasible minimizer suffices by the surviving edge. If the first feasible price is positive, a sequence from below has a constant subsequence of minimizing tuples with size $>T$. That tuple also minimizes at the first price. Each block optimizes separately, so a path changing one block at a time to a feasible minimizing tuple stays minimizing. At the first downward crossing the integer size $s$ lies in $[T-m+1,T]$. No monotonicity of the path is required. Inserting a surviving edge in the inner maxima gives $\sum_i D_i(p)\ge ps+w\cdot b-Cpk\ge w\cdot b$.

**The expectation uses the right objective.** Before drawing any masks, greedily choose disjoint pieces $E_j$ as in the paper and fix vectors $v_j$ attaining $u_i(E_j)$. Use empty pieces forever once empty is optimal. There are at most $|V_i|$ nonempty steps. The infinite tail of zero pieces merely encodes failure to receive any nonempty piece. For each position the first availability has distribution $\alpha_j=(1-L)L^{j-1}$ by independence across steps. Summing the positional contributions at step $j$ gives $\alpha_j\sum_a\lambda_a\cdot v_j=\alpha_j u_i(E_j)$. No independence across positions is needed. With $e_j=|E_j|$ the greedy inequality gives

$$
\sum_j\alpha_j u_i(E_j)\ge D_i(p)+p\sum_j e_j
\left(C\alpha_j-\sum_{h>j}\alpha_h\right)=D_i(p).
$$

Indeed $C\alpha_j=L^j$ and only finitely many $e_j$ are nonzero. Taking a maximum over the finite arrays can only increase the expectation. This proves the deletion condition separately for each weight and deletion set. Rounding then contradicts $P_r$ and integrality yields $\tau\le\lceil Ck\rceil+B(rd)-1$.

The limiting claim needs the complete examples and a uniform $B(rd)=o(k)$. Restricting to edges disjoint from $s$ fixed vertices costs at most $s$ by adjoining those vertices to a residual transversal. The canonical singleton representation works because an edge-free set misses a minimal transversal contained in its complement. The number of minimal transversals need not be small.

## 3. Checking the extraction obstruction in §2

[Source, lines 112–183](../../scores/scores.tex#L112-L183). Use base-two logarithms here. Keep $\varepsilon,\delta$ fixed throughout, and choose $b,\gamma,c$ in that order. Write $n=\lceil7k/4\rceil-1$ and $g(x)=(1+x)\log_2(1+x)-x\log_2 x$.

1. **Thinning.** For any seven edges, $7k>4n$ forces some vertex into at least five. Any two remaining edges intersect since $2k>n$. Pad shorter nonempty lists by repetitions. This property passes to every thinning. With retention probability $2^{-bk}$ and $0<b<g(\varepsilon/2)$, each fixed set of size $m=\lfloor(1+\varepsilon/2)k\rfloor$ fails to contain an edge with probability at most $\exp(-2^{(g(\varepsilon/2)-b+o(1))k})$, by Stirling's formula and independence. A union bound over $2^n$ sets gives $\tau\ge n-m+1\ge(3/4-\varepsilon)k$ with probability tending to one. Choose $\gamma\in(0,1/4)$ with $g(\gamma)<\min(b/2,\delta/32)$. One prescribed set of size $\lfloor(1+\gamma)k\rfloor$ has expected edge count tending to zero. Its complement gives $\tau<3k/4$ with probability tending to one.

2. **Representation and compression.** Suppose some $G$ has $\tau(G)\ge\delta k$ and $B(d)\le ck$, where $c\le\min(\delta/16,\gamma/4)$. One can restrict to the ground set in the construction and pad missing isolated vertices by singleton blocks. Restriction leaves the representation valid on subsets of the restricted ground set. Padding cannot increase the old bound on the largest $d$ blocks since the vertices of an edge already require more than $d$ blocks under this bound. Delete vacuous coordinates, divide by the positive thresholds and cap at one. This preserves success by nonnegativity. Some coordinate remains since the empty set fails. In particular $d\le ck$ and every block has size at most $ck$.

   Put $\rho=\delta/8$, $\theta=\gamma/4$, $\eta=\theta\rho/8$. For each nonzero nonempty menu $A$, the symmetric convex hull of $A$ and $-A$ contains a relative neighborhood of zero in its span. In dimension $h\le d$, disjoint open balls of radius $\eta/2$ about an $\eta$-separated net in $A$ fit in the ball of radius $1+\eta/2$. Volume gives the bound $(1+2/\eta)^h$. Take a maximal net to ensure coverage. Zero and empty menus are kept separately. For a simplex weight $z$, the support function of this symmetric ball is $\max_{x\in A} z\cdot x$ by nonnegativity. Approximating a maximizer and flooring coordinates to multiples of $\eta/n$ therefore retains at least $(1-\eta)\max_{x\in A}z\cdot x-\eta/n$. Each retained vector is dominated by a genuine option on the same subset. Hence every union accepted by the compressed tests contains an edge of $G$, so its size is at least $k$.

3. **Avoidance and the size coordinate.** Forbid a set $D$ of at most $\lfloor\delta k/4\rfloor$ points, restrict each menu accordingly, and add $|V_i|-|X|$ to the vector on $X$. This coordinate counts forbidden points as saved. The full target is $(\mathbf1,n-(1+\gamma)k)$. Delete any at most $d$ blocks of total size $R\le ck$. The target still uses the original $n$. Empty choices give $n-R$ on the last coordinate if only that coordinate has positive weight. Otherwise divide all weights by the total on the first $d$ coordinates, giving a simplex weight $z$ there and an arbitrary nonnegative last weight.

   An edge survives the prohibition and block deletions. Its representation, followed by compression, gives scalar score at least $1-2\eta$ on the first coordinates and savings at least $n-R-k$. The compression costs at most $\eta$ in total additive error because there are at most $n$ blocks.

   For a second choice let $S$ be the sum of the uncompressed block maxima $h_i$ for $z$ outside the deleted blocks, still avoiding $D$. Take the shortest prefix by decreasing $h_i/|V_i|$ reaching total size $\delta k/4$. It exists since $n-R\ge k$ and overshoots by at most $ck$. Its maxima sum to at least $(\delta k/4)S/(n-R)\ge\rho S$ by comparing weighted average densities. Prohibiting this prefix as well costs at most $\delta k/2+2ck<\delta k$. A surviving edge forces $(1-\rho)S\ge1$. Thus compressed maxima sum to at least $(1-\eta)/(1-\rho)-\eta\ge1+\rho/2$, using $\eta\le\rho/8$. Savings are nonnegative.

   Mix the second choice with probability $\theta$ and the first with $1-\theta$. Score is at least $1-2\eta+\theta\rho/2\ge1$. The shortfall in savings relative to $n-k$ is at most $R+\theta(n-R-k)\le\gamma k/2$. Thus the scalar maximum dominates the target for each weight, even though neither choice need meet both requirements. The lemma in dimension $d+1$ now yields actual choices in **all** blocks avoiding $D$, with union size at most $\lfloor(1+\gamma)k\rfloor$. The family $\mathcal F$ of all such compressed successes with this size bound is defined before $D$ is chosen. It satisfies all three required properties simultaneously.

4. **Counting without conditioning on a random representation.** For a fixed collection with the size and avoidance properties, take $D$ uniform of size $t=\lfloor\delta k/4\rfloor$. A member avoids $D$ with probability at most $(1-k/n)^t\le2^{-t}$ by sampling without replacement. Hence $|\mathcal F|\ge2^t$. Each member has at most $2^{(g(\gamma)+o(1))k}$ candidate edges. Each candidate occurs in at most that many members, since $n-k\le k$ and $H_2(\gamma)\le g(\gamma)$. The last inequality follows by differentiating $g(x)-H_2(x)$, which vanishes at zero and has derivative $\log_2((1+x)/(1-x))>0$.

   Greedy packing removes at most the product of those two bounds per selected member, leaving a selection of at least $2^{\delta k/8}$ members with disjoint candidate lists for large $k$. Their success events are independent, each of probability at most $2^{(g(\gamma)-b+o(1))k}<1/2$. The probability all succeed is at most $2^{-2^{\delta k/8}}$.

   The partition, dimension and menu lengths may be encoded together with the rounded entries. With at most $n2^{ck}$ menus, at most $(1+2/\eta)^{ck}$ entries per menu, and polynomially many bits per vector, the total bit length is below $2^{\delta k/16}$ for large $k$ if $c(1+\log_2(1+2/\eta))<\delta/16$. The grid is fixed once the parameters and $k$ are fixed. Pad descriptions to a common length. Union bounding over at most $2^{2^{\delta k/16}}$ descriptions absorbs arbitrary dependence of a candidate representation on the thinning. This proves the claimed obstruction. Passing to an edge-critical subfamily preserving $\tau$ retains it because every subfamily of the smaller family was already tested.

## 4. Checking the linear tests in §3

[Source, lines 185–241](../../scores/scores.tex#L185-L241). Logarithms in this section are natural. For each nonnegative test $w$, use its strongest valid threshold $b(w)=\min_{E\in H}w(E)$. If $b(w)=0$ the strict detection event is empty. The maximum over tests exists since a finite ground set has only finitely many distinct events.

### Chernoff estimate and the number of tests

For a nonempty $k$-uniform family let $\ell=\tau-1$. Order weights decreasingly. There is an edge avoiding the first $\ell$ vertices. Consequently the next $k$ weights sum to at least $b(w)>0$ and their first weight $a$ is positive. Discarding later weights and capping the first $\ell$ at $a$ decreases the sum on every set weakly. Divide by $a$. If $s$ is the sum of the next $k$ normalized weights and $Y$ the retained normalized random sum, then detection implies $Y<b(w)/a\le s\le k$.

For $\lambda>0$ put $A=1-p+pe^{-\lambda}$. The function $u\mapsto\log(1-p+pe^{-\lambda u})$ is convex, hence bounded above on $[0,1]$ by the chord $u\log A$. Markov applied to $e^{-\lambda Y}$ and independence give the bound $e^{\lambda s}A^{\ell+s}\le e^{\lambda k}A^{\ell+k}$ since $e^\lambda A\ge1$. Under $\ell>k(1-p)/p$, setting $\lambda=\log(p\ell/((1-p)k))>0$ gives $A=(1-p)(k+\ell)/\ell$. Substitution gives $e^{-I}$ with

$$
I=k\log\frac{k}{p(k+\ell)}+\ell\log\frac{\ell}{(1-p)(k+\ell)}.
$$

Draw independent equalized masks across vertices. For each position the allowed vertices are a Bernoulli sample with $p=1-L(r)$. The positions may be dependent. Under $P_r$ at least one must contain no edge, so the common edge-free probability is at least $1/r$. If containment is the conjunction of $d$ nonnegative thresholds, every edge-free set fails at least one test, whose threshold is at most $b(w)$. Therefore $1/r\le d M_p(H)$ and $I\le\log(rd)$ in the stated range. As a function of $x=\ell/k$, $I/k$ vanishes at $(1-p)/p$ and has positive derivative $\log(x/((1-p)(1+x)))$ above it. This excludes every fixed positive excess when $\log d=o(k)$ uniformly. The difference between $\ell$ and $\tau$ contributes $1/k$ after normalization. The complete examples use a single cardinality threshold.

### One-test detection and fractional covers

The equivalence uses rank at most $k$, fixed $0<p<1$ and nonempty finite families of nonempty edges. Neither direction needs $P_r$. Write $H_D$ for the edges disjoint from $D$, and $\tau^*$ for minimum fractional cover weight.

**Necessity.** The deletion condition is equivalent to convergence to zero of

$$
\min_D\max\left( |D|/k,\ (\tau^*(H_D)-1/p)_+\right).
$$

If it fails, choose a subsequence and $\delta>0$ so that this minimum exceeds $\delta$. Put $z=1/p+\delta$, $m=\lfloor\delta k\rfloor>0$ for large $k$, and $a=z/m$. Normalize any positive-threshold test to minimum edge weight one and cap at $a$. At least $m$ cuts give total capped weight $W\ge ma=z$. With fewer cuts, delete the cut vertices. The untouched weights cover the residual edges and again $W\ge z$. The decrease of weights preserves the implication from detection to a capped sum below one. The chord estimate after dividing by $a$ bounds its probability by

$$
\exp\left(\frac{\lambda+W\log(1-p+pe^{-\lambda})}{a}\right)
\le \exp\left(\frac{\lambda+z\log(1-p+pe^{-\lambda})}{a}\right).
$$

The latter numerator vanishes at zero and has derivative $1-pz=-p\delta$. Some fixed $\lambda>0$ makes it strictly negative uniformly over tests. Since $1/a=\Theta(k)$, this contradicts subexponential detection on the subsequence.

**Sufficiency.** If $H_D$ is empty then $\mathbf1_D$ gives threshold at least one and detects every sample missing $D$. Otherwise choose a residual cover supported off $D$ of weight at most $1/p+\eta$ with $\eta\to0$ and $\eta\ge k^{-1/3}$. Remove weights below $\eta/k$ and divide the rest by $1-\eta$. Every residual edge lost at most $\eta$ before division. Support size is at most $(1/p+\eta)k/\eta$ and total weight is at most $1/p+C_0\eta$ for $C_0=2(1+1/p)$ once $\eta\le1/2$. Add weight one at each point of $D$ so that all edges have weight at least one.

Condition on missing $D$, an event independent of the retained support $S$. Use $q=p-A_0\eta$ on $S$, with $A_0=p(1+pC_0)$. For large $k$, $0<q<p$ and $q(1/p+C_0\eta)\le1-\eta$. Markov gives probability at least $\eta$ for the event $F$ of weight strictly below one under $q$. The likelihood ratio $Z$ of the $q$-law to the $p$-law on $S$ satisfies

$$
\mathbb E_p Z^2=
\left(\frac{q^2}{p}+\frac{(1-q)^2}{1-p}\right)^{|S|}
=\left(1+\frac{(p-q)^2}{p(1-p)}\right)^{|S|}
\le \exp(O(k\eta)).
$$

Cauchy–Schwarz gives $\Pr_p(F)\ge\Pr_q(F)^2/\mathbb E_pZ^2$. Multiplying by $(1-p)^{|D|}$ yields $\exp(-o(k))$ as a lower bound since $|D|=o(k)$, $k\eta=o(k)$ and $|\log\eta|=O(\log k)$. Finally, $k$ disjoint $k$-edges give edge-free mass $(1-p^k)^k\to1$ while $o(k)$ deletions leave $k-o(k)$ disjoint edges requiring at least that much fractional cover weight. This verifies the stated distinction between edge-free mass and detection by one test.
