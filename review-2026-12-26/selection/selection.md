# Selection §§7–8 with a fixed initial family

[Guide and replay](README.md) · [Original paper](../../selection/selection.md) · [Exchange with a global minimum](exchanges.md)

The labels (7)–(10) below belong to the selection paper. **All four conclusions are written proofs.** The formal results cited below provide inputs or individual steps. The proof of (9) makes explicit how to use the local exchange lemmas without assuming a global minimum.

## What enters from §6

Let $H$ be a finite nonempty family of $k$-sets, $k\ge1$, with $P_7$. Put $\tau(H)=\ell+1$. Assume $3k+2\le4\ell$ and $8\ell\le7k$. Fix any minimizing selection $\mathcal A=\mathcal P\cup\{J\}$ with $\mathcal P\subseteq H$, $|\mathcal P|\le5$ and $J\in H$. Use all unordered covering pairs on $\bigcup H$, allowing equality and redundant partners. Write $S$ for the union of their endpoints, $T=S\cap J$, $N=S\setminus J$ and $c=\ell-|T|$. A pair covers a family if it meets every member. Define $\Gamma_N(X)$ for $X\subseteq T$ by taking all partners in $N$ of points of $X$ in covering pairs of $\mathcal A$. Define $\Gamma_T$ in the opposite direction. Both count distinct neighbors.

* [`Erdos644.Fano.vivos` and `MinimoInterior`](../../selection/lean/Fano.lean#L595-L600) give $T$ and the assertion that a number is a lower bound over all eligible selections. For the chosen selection use its actual $|T|$ as that number. A covering set of size at most two containing a point of $J$ is a covering pair in the above convention. If a redundant point outside $\bigcup H$ occurs in a Lean set, dropping it preserves coverage and the marked point.
* Within `Erdos644.Anclaje`, [`minimo`](../../selection/lean/Anclaje.lean#L147-L160) gives attainment. For the fixed minimizer, [`todo_minimo`](../../selection/lean/Anclaje.lean#L163-L173) gives `Cota` and a family satisfying [`Ampliacion`](../../selection/lean/Anclaje.lean#L65-L70) with at most five additions, each avoiding $T$. [`capacidad`](../../selection/lean/Anclaje.lean#L133-L144) applied to `Cota` under the two numerical hypotheses gives $|T|\le\ell$ and $4c\ge k$.
* [`Erdos644.exists_reply`](../../selection/lean/Erdos644/Defs.lean#L56-L66) gives a real edge of $H$ disjoint from any request of size at most $\ell$. [`Erdos644.Anclaje.grupos`](../../selection/lean/Anclaje.lean#L18-L41) implements a reusable step. Given a forbidden set $T'$, capacity $d$ with $|T'|+d\le\ell$ and $|Y|\le nd$, it supplies at most $n$ edges avoiding $T'$ that together omit each point of $Y$ at least once. In the written arguments we may ask for exactly $n$ replies, one per group including empty groups. For $n>0$ this gives a first reply even if $Y$ is empty.

Let $u$ be the minimum number of additional edges needed to destroy all covering pairs of $\mathcal A$. Allow **all** additions in $H$, including those meeting $T$. We have

$$
2\le 8-|\mathcal A|\le u\le5.
$$

Indeed $|\mathcal A|\le6$, $P_7$ rules out a witness of size below eight, and `todo_minimo` supplies a candidate. Every list with fewer than $u$ additions has a covering pair, since discarding repetitions and old edges can only decrease the number added. This is the only minimality used below.

## §7. Updating the endpoints

### Proposition 4, equation (7)

Fix any list $R_1,\ldots,R_b$ in $H$ with $0\le b\le u-2$. Keep exactly the pairs meeting $\mathcal A$ and all $R_i$. Let $T_b,N_b$ be their endpoint sets inside and outside $J$. Then

$$
|N_b|\ge (u-1-b)(\ell-|T_b|)+1. \tag{7}
$$

**Written proof.** Set $n=u-1-b\ge1$, $d=\ell-|T_b|\ge c$ since $T_b\subseteq T$. If $|N_b|\le nd$, partition $N_b$ into $n$ groups of size at most $d$. For each group request a reply avoiding it together with $T_b$. Every prospective covering pair has an endpoint in $T_b$ by $J$. To hit the first new reply it must have a second, distinct endpoint outside $J$, because every endpoint inside $J$ lies in $T_b$. That point lies in $N_b$. The reply for its group misses both endpoints. This contradicts $b+n=u-1$. Neither the first $b$ edges nor their order was restricted.

### Lists avoiding the original $T$

For $1\le b<u$, if each $R_i$ avoids $T$, then

$$
N_b=N\cap\bigcap_{i=1}^{b}R_i,\qquad T_b=\Gamma_T(N_b).
$$

**Written proof.** One endpoint must be in $T$, so the other meets every $R_i$ and cannot belong to $T$. The latter endpoint lies in $N$. Conversely, each point of $N$ has a partner in $T$ since $J$ must be hit. If the point lies in every $R_i$, it keeps **every** original partner in $T$. This proves both equalities. For $b\le u-2$, substitute $\ell-|T_b|=c+|T\setminus T_b|$ into (7) to see the gain of $(u-1-b)|T\setminus T_b|$. For $b=u-1$ minimality still gives a covering pair and hence $|N_b|\ge1$. There is no common choice of an exterior endpoint asserted across different lists.

### Corollary 5, equation (8)

For $1\le b\le u-2$ take any $X\subseteq T$ with $|\Gamma_N(X)|\le bc$. Then

$$
\min(k,|N|-|\Gamma_N(X)|)\ge (u-1-b)(c+|X|)+1. \tag{8}
$$

**Written proof.** Split $\Gamma_N(X)$ into $b$ groups of size at most $c$ and request an edge avoiding $T$ and each respective group. The resulting $N_b$ lies in $R_1\cap(N\setminus\Gamma_N(X))$, giving the two upper bounds on its size. Its neighborhood in $T$ misses $X$. Hence $|T_b|\le|T|-|X|$, and (7) proves (8).

**When $u=5$.** For every $R$ avoiding $T$, the equalities above and (7) at $b=1$ give
$$
|R\cap N|\ge3(\ell-|\Gamma_T(R\cap N)|)+1.
$$
For any $X$ with at most $c$ exterior neighbors, (8) at $b=1$ gives $k\ge3(c+|X|)+1$. Thus
$$
|X|\le (k-1)/3-c\le k/12-1/3<\lceil k/12\rceil .
$$
For nonempty $\mathcal C\subseteq\mathcal A$, put $X=T\setminus\bigcup\mathcal C$. A point of $X$ hits none of $\mathcal C$, so $\Gamma_N(X)\subseteq N\cap\bigcap\mathcal C$. If this last intersection has size at most $c$, the same bound on $|X|$ follows. The argument only used the $k$ term on the left of (8).

## §8. Exchanging an added edge

### Proposition 6, equation (9)

Order a shortest extension as $B_1,\ldots,B_u$. All its entries are distinct and outside $\mathcal A$, since a repetition or old edge could be dropped. A private pair at $i$ meets $\mathcal A$ and all added edges except $B_i$, which it misses. Minimize the first two private-pair counts lexicographically over ordered extensions of length $u$ destroying every covering pair. This is a finite nonempty collection, and $u\ge2$.

Let $W_i$ consist of the endpoints of private pairs at $i$. Let $D_{ij}$ consist of the endpoints of pairs covering $\mathcal A$ that miss exactly $B_i,B_j$ among the additions. Put $j=1$ for $i>1$ and $j=2$ for $i=1$. Then simultaneously
$$
Z_i=W_i\cup D_{ij}\subseteq S\setminus B_i,\qquad |Z_i|\ge\tau(H)-2. \tag{9}
$$

**Written proof.** Deleting one added position restores a covering pair by minimality. It must miss the deleted edge. If a singleton covered the retained family, supplementing it by a point of the deleted edge would cover the entire list. Thus the private pairs have two distinct, essential endpoints.

For any $R\in H$ disjoint from $Z_i$, replace $B_i$ by $R$ and leave every other position fixed. Every pair meeting the retained family is private at $i$ and misses $R$. Hence the replacement remains admissible and its private pairs at $i$ are exactly the old ones. A new private pair at $j$ hits $R$ and previously missed either just $B_j$ or both $B_i,B_j$. The latter would lie entirely inside $D_{ij}$ and could not hit $R$. Therefore the new private pairs at $j$ are precisely the old ones hitting $R$. Their count cannot fall, by the first lexicographic comparison for $i>1$ and by the second with the first fixed for $i=1$.

Fix any private pair $e$ at $j$. Every edge either hits $Z_i$ or, by this comparison, hits $e$. Thus $\tau(H)\le |Z_i\cup e|\le |Z_i|+2$. Both kinds of pairs defining $Z_i$ meet $\mathcal A$ and miss $B_i$, giving the inclusion. All comparisons start from the same minimizer.

**Lean correspondence.** In [`Erdos644.IntercambioPrivadas`](../../selection/lean/Intercambio.lean), index the entire list, including the fixed positions. Use [`privada_de_resto`](../../selection/lean/Intercambio.lean#L64), [`conserva` and `fijas`](../../selection/lean/Intercambio.lean#L98-L125) and [`identidad`](../../selection/lean/Intercambio.lean#L128) for a change at an added position. The local comparison [`MinIntercambio`](../../selection/lean/Intercambio.lean#L179-L181) holds here because every replacement at that position that still has no covering pair keeps $\mathcal A$ fixed. If $i=1$, any such replacement must avoid $W_i$ or an old private pair would cover the new family. This fixes the first count. [`transversal`](../../selection/lean/Intercambio.lean#L197-L199) now applies directly to a private pair at $j$. Its distinct-pair convention agrees for private pairs by the singleton argument. Allowing repeated endpoints in doubly missing pairs can only enlarge the endpoint set, preserving the lower bound. The inclusion holds for those pairs too.

The global [`Menores`](../../selection/lean/Intercambio.lean#L222-L223) premise of `cota` and the unrestricted competitors of `LexDos` in `comparacion` are unavailable in general. The local argument above supplies deletion and comparison only for added positions. In particular `testigo` does not certify (9) for this prescribed family.

### Equation (10) and the last bound

If $u\ge3$, every $B\in H$ satisfies
$$
|(B\cap N)\cup\Gamma_N(B\cap T)|\ge(u-2)c+1. \tag{10}
$$

**Written proof.** If the union had size at most $(u-2)c$, split it into $u-2\ge1$ groups. Take one reply per group avoiding it together with $T$. Add $B$ as well. Fewer than $u$ additions were made, so a pair covers the enlarged family. The replies force an inside endpoint $x\in T$ and an outside endpoint $y\in N$. If $y$ hits $B$, it lies in $B\cap N$. Otherwise $x$ hits $B$ and $y\in\Gamma_N(B\cap T)$. In both cases the reply to the group containing $y$ misses the pair.

By (7) at $b=0$, $e=|N|-(u-1)c-1\ge0$. Since $|S|=\ell-c+|N|$, we have $z=|S|-\ell+1=(u-2)c+2+e$. By (9), $|S\cap B_i|\le |S|-(\tau(H)-2)=z$. The neighborhood in (10) lies in $N$, so subtracting $|B_i\cap N|$ removes exactly its overlap with the first term of that union as well as the rest of the first term. Thus for $u\ge3$,
$$
\begin{aligned}
|\Gamma_N(B_i\cap T)\setminus B_i|
&\ge (u-2)c+1-|B_i\cap N|\\
&\ge (u-2)c+1-z+|B_i\cap T|\\
&= |B_i\cap T|-1-e .
\end{aligned}
$$

This forces a new neighbor only for $|B_i\cap T|>1+e$. No step forces a violation when $u=5$. Even a successful reduction to two additions may still leave eight edges, consistent with $P_7$.
