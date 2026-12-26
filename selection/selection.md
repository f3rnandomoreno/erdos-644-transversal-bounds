# Selecting and extending six edges in Erdős problem 644

**Abstract.** We study the first question of [Erdős problem 644](https://www.erdosproblems.com/644). Among at most six edges, mark one and count its points that occur in a transversal of size at most two. We bound the minimum count using seven edges whose omissions contain lines of the Fano plane. For a fixed positive excess above the conjectured coefficient, the bound saves a linear number of points over an elementary construction. Every minimizing selection can then be extended to a family of at most eleven edges with no transversal of size at most two. We also give necessary conditions for such an extension to require five additional edges. These results leave the first question open.

## 1. The minimum inside a marked edge

Let $\mathcal H$ be a finite nonempty family of $k$-element sets, $k\ge1$, on $V=\bigcup\mathcal H$. A transversal meets every edge. Write $\tau$ for its minimum cardinality and put $\ell=\tau(\mathcal H)-1$. For every set of at most $\ell$ points, some edge of $\mathcal H$ avoids the whole set. We call such an edge a **response**. All responses come from the same family. They may repeat, and each set to be avoided may depend on earlier responses.

A **pair** is an unordered pair of points, allowing equality. Thus a pair can represent a singleton, and we keep pairs even when one point alone suffices. Property $P_7$ requires that every subfamily of at most seven edges have a transversal of size at most two. Equivalently, every list of seven edges with repetitions admits a pair meeting them all. Write $f(k,7)$ for the maximum transversal number under this condition. Q1 asks whether $f(k,7)/k\to3/4$.

For a nonempty subfamily $\mathcal A$, let $S(\mathcal A)$ be the union of the endpoints of **all** pairs meeting every edge of $\mathcal A$. A selection consists of $\mathcal P\subseteq\mathcal H$ with $|\mathcal P|\le5$ and $J\in\mathcal H$. Define

$$
\mathcal A=\mathcal P\cup\{J\},\qquad
T=S(\mathcal A)\cap J,\qquad
m=\min_{\mathcal P,J}|T|.
$$

Every pair meeting $\mathcal A$ has an endpoint in $T$. If a point misses three edges of $\mathcal A$ whose common intersection is empty, it cannot belong to $S(\mathcal A)$, since its partner would have to meet all three.

**Theorem 1 (deficit).** Assume $P_7$, $p=\lceil k/2\rceil\le\ell$ and $8\ell\le7k$. Set $r=\ell-p$ and $\Delta=k-2r-m$. Then

$$
\Delta\ge0,\qquad 4\ell\le3k+130\Delta+92. \tag{1}
$$

In particular every minimizing selection satisfies

$$
|T|\le k-2r-\max\left(0,\left\lceil\frac{4\ell-3k-92}{130}\right\rceil\right).
$$

The upper hypothesis on $\ell$ is explicit throughout. For $k\ge8$ it follows from the [upper bound of Fon-Der-Flaass, Kostochka and Woodall](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf#page=5), Theorem 2, which gives $\tau(\mathcal H)\le\lceil7k/8\rceil$. If $\ell\ge(3/4+\varepsilon)k$, (1) forces $\Delta\ge(4\varepsilon k-92)/130$. A large deficit remains possible.

**Theorem 2 (extension with a prescribed selection).** Assume $P_7$ and

$$
3k+2\le4\ell,\qquad 8\ell\le7k. \tag{2}
$$

For every selection attaining $m$ there is a family $\mathcal B$ with $\mathcal A\subseteq\mathcal B\subseteq\mathcal H$, $\tau(\mathcal B)>2$, and $8\le|\mathcal B|\le11$. At most five edges are added, all disjoint from $T$. Under $7k+3\le9\ell$ at most four suffice, giving a total of at most ten. Under $5k+2\le6\ell$ at most three suffice, giving a total of at most nine.

For comparison, the [nine-edge selection theorem](https://erdosproblems.ai/wiki/research/erdos_644/degree_bounded_selections#a-nine-edge-witness-at-the-three-quarter-threshold) gives a subfamily with transversal number greater than two and at most nine edges when $\tau(\mathcal H)>\lceil3k/4\rceil+1$. Its selection is unrestricted. It gives no guarantee of containing a specified $\mathcal A$. Our proofs do not use that theorem.

## 2. A restriction on three edges

First assume $p\le\ell\le k$. Fix $J$ and choose disjoint $r$-sets $X_1,X_2\subseteq J$. This is possible since $2r\le\ell\le k$. Choose an edge $A$ avoiding their union. For each $X_i$ choose two further edges, each avoiding $X_i$ together with one of two complementary parts of $A$ of sizes at most $p$. The cost of each request is at most $r+p=\ell$. The two edges and $A$ have empty common intersection and all miss $X_i$. Taking these five edges together with $J$ gives $m\le k-2r$, so $\Delta\ge0$. This argument does not require $P_7$.

For the proof of (1) set

$$
t=k-\ell,\qquad M=p-\Delta,\qquad h=\ell-M,\qquad d=k+1-2M.
$$

Here $d\ge0$, $k=m+r+h$ and $M-h=t+1-d$. We prove that $P_7$ is impossible under the following sufficient conditions, with $M\ge0$.

$$
t<m,\quad t\ge7d+3,\quad h\ge2d,\quad
\ell\ge11d+3,\quad 3h\ge\ell+34d+13. \tag{3}
$$

Only the lower bound $|T|\ge m$ for every selection will be needed in this construction.

**Lemma 3.** For any $A,J,F\in\mathcal H$,

$$
|A\cap J|<m,\quad |A\cap F|<M
\quad\Longrightarrow\quad |J\setminus(A\cup F)|\le h. \tag{4}
$$

**Proof.** Otherwise take $h+1$ points $X$ in $J\setminus(A\cup F)$. A response $G$ can avoid $X\cup(A\cap F)$ since its size is at most $h+1+M-1=\ell$. Every point of $X$ misses $A,F,G$ and these three have empty intersection. Since $|J\setminus A|\ge k-m+1=h+1+r$, choose another $r$ points $Y$ in $J\setminus(A\cup X)$. As above, take two responses avoiding $Y$ together with opposite parts of $A$. In this selection with marked edge $J$, the $h+1+r$ points of $X\cup Y$ have no partner. This leaves at most $m-1$ endpoints in $J$, a contradiction. $\square$

## 3. Finding two edges with controlled intersection

Assume (3). We first obtain edges $A,F$ with

$$
t-4d\le w=|A\cap F|\le t<m. \tag{5}
$$

Choose $A_0$ arbitrarily and $F_0$ avoiding $\ell$ points of $A_0$. Write $I_0=A_0\cap F_0$ and $E_0=F_0\setminus A_0$. Then $|I_0|\le t$ and each side of the symmetric difference has at least $\ell$ points. Choose $h+1$ points on each side, denoted by $X\subseteq A_0\setminus F_0$ and $Y\subseteq E_0$. Reserve $R\subseteq I_0$ of size $\min(|I_0|,d+1)$. We have

$$
|X\cup(I_0\setminus R)|\le h+1+\max(0,t-d-1)=M-1.
$$

Enlarge this set within $A_0$ to size $M-1$ and take a response $G$ avoiding the enlargement together with $Y$. The cost is $\ell$. It misses more than $h$ points on each side, so (4) in the two orientations forces $|A_0\cap G|,|F_0\cap G|\ge M$. Consequently,

$$
M\le |A_0\cap G|\le k+1-M,\qquad
|E_0\cap G|\ge M-d-1,\qquad |E_0\setminus G|\ge h+1.
$$

Indeed, $G$ meets $I_0$ only in $R$. Now enlarge $A_0\cap G$ inside $A_0$ to size $k+1-M$. Take a response $A$ avoiding this enlargement, $d$ points of $E_0\cap G$ and $h-2d$ points of $E_0\setminus G$. These choices fit since $M=h+t+1-d\ge 2d+1$ and $h\ge2d$. The cost is $k+1-M+d+h-2d=\ell$.

We have $|A\cap A_0|\le M-1$, hence (4) gives $|E_0\setminus A|\le h$. Of these omissions at least $h-2d$ lie outside $G$. Thus $A$ contains all but at most $2d$ points of $E_0\cap G$. Also $A\cap G$ misses $A_0$ and omits the designated $d$ points in $G\setminus A_0$. It follows that

$$
M-3d-1\le |A\cap G|\le k-M-d=M-1.
$$

Finally take $F$ avoiding $\ell$ points of $A$, so $w\le t<m$. By (4), $|F\setminus(A\cup G)|\le h$. Hence $k-w\le k-|A\cap G|+h$, giving $w\ge M-3d-1-h=t-4d$ as required.

## 4. Seven responses from the Fano plane

Put $I=A\cap F$, $X=A\setminus F$, $E=F\setminus A$ and $U=A\cup F$. By (3) and (5),

$$
w\ge3d+3,\qquad \ell\le |X|=|E|=k-w\le\ell+4d.
$$

Our aim is to choose seven responses $H_1,\ldots,H_7$ so that each point of $V$ is absent from all three positions in at least one of the lines

$$
123,\quad145,\quad167,\quad246,\quad257,\quad347,\quad356.
$$

Any two of these lines meet. Thus any pair of points will miss at least one of the seven edges.

**Allocation on the two sides.** Define

$$
b=\left\lfloor\frac{\ell-11d-3}{6}\right\rfloor,\qquad a=h+1-2b.
$$

Here $b\ge0$, and $2b\le(\ell-11d-3)/3\le h$ by (3). Moreover

$$
a+6b=h+1+4b
\ge \frac{\ell+34d+13}{3}+1+\frac{2(\ell-11d-8)}{3}
=\ell+4d.
$$

On each of $X,E$ separately, assign every point to a line, using at most $a$ points on $123$ and at most $b$ on each other line. Let $W_i$ consist of all points assigned to lines containing $i$. For $i\le3$ there are two other lines through $i$, giving at most $a+2b=h+1$ points of $W_i$ on each side. For $i\ge4$ there are three lines through $i$, all different from $123$, so

$$
|W_i|\le6b\le\ell-11d-3. \tag{6}
$$

**The first three responses.** For $i\le3$ enlarge $W_i\cap X$ and $W_i\cap E$ on their respective sides to sets $X_i,E_i$ of size $h+1$ each. For any $Q\subseteq V\setminus U$ and $R_i\subseteq I$ with $|R_i|=d+1+|Q|$, ask $H_i$ to avoid

$$
X_i\cup E_i\cup(I\setminus R_i)\cup Q.
$$

This costs $2h+1+w-d\le2h+1+t-d=\ell$. Both orientations of (4) force $|A\cap H_i|,|F\cap H_i|\ge M$. Writing $Z_i=H_i\setminus U$, inclusion-exclusion gives

$$
|Z_i|\le k-2M+|H_i\cap I|\le 2d+|Q|.
$$

First use $Q=\varnothing$ for $i=1,2$ with disjoint $R_1,R_2$ of size $d+1$. After observing the two responses, use $Q=Z_1\cap Z_2$ for $i=3$. If $q=|Q|$, then $q\le2d$ and $d+1+q\le w$, so an $R_3$ of the required size exists. With $R=R_1\cup R_2\cup R_3$ and $Z=Z_1\cup Z_2\cup Z_3$,

$$
|R|\le3d+3+q\le5d+3,\qquad
|Z|\le 2d+2d-q+2d+q=6d.
$$

Every point of $R$ misses at least one of the first two responses because $R_1,R_2$ are disjoint. Every point of $Z$ misses at least one of the first three because $H_3$ avoids $Z_1\cap Z_2$.

**The final four responses.** For $4\le i\le7$ choose $H_i$ avoiding $W_i\cup R\cup Z$. This is possible by (6). Each point of $X\cup E$ misses its assigned line. Points of $I\setminus R$ and of $V\setminus(U\cup Z)$ miss $123$. Points of $R\cup Z$ miss all four final positions and at least one of the first three, so they too miss a line. This proves the claimed contradiction to $P_7$ under (3).

## 5. The constants in Theorem 1

Suppose $D=4\ell-3k>130\Delta+92$. Put $\eta=k+1-2p$, equal to one for even $k$ and zero for odd $k$. Then $d=2\Delta+\eta$. Since $8\ell\le7k$, we have $D\le4t$. In particular

$$
t\ge D/4\ge(130\Delta+93)/4\ge7d+3,\qquad
m-t=t+1-\eta-\Delta>0.
$$

Also $M=p-\Delta>0$ since $2p\ge k\ge t$ and $t>2\Delta$. As $\ell\ge D$, we have $\ell\ge11d+3$. Finally,

$$
2(3h-\ell)=D-3(1-\eta)+6\Delta.
$$

For even $k$, $D$ is even, so $D\ge130\Delta+94$. For odd $k$, $D\ge130\Delta+93$ suffices. In either case the right side is at least $68d+26$, which yields both $3h\ge\ell+34d+13$ and $h\ge2d$. All of (3) holds. The seven responses in Section 4 contradict $P_7$, proving (1). $\square$

## 6. Preserving the selection

Under (2), fix any minimizing selection and keep $\mathcal A,J,T$ fixed. Write

$$
S=S(\mathcal A),\qquad N=S\setminus T,\qquad c=\ell-|T|.
$$

From $m\le k-2r$ we get $m+2\ell\le k+2p\le2k+1$, so $c\ge3\ell-2k-1$. In particular $4c\ge k$ by (2). The same estimate holds for every selection satisfying $130|T|+4\ell\le3k+130(k-2r)+92$, since $4\ell\ge3k+2$ and $|T|$ is integral.

**Proof of Theorem 2.** More generally, suppose $k\le nc$ with $n$ a positive integer. Choose any response $R$ avoiding $T$. Partition $R$ into $n$ groups of size at most $c$, allowing empty groups. For each group take a response avoiding that group and $T$. A pair meeting $\mathcal A$ must have an endpoint in $T$. Its other endpoint would have to belong to $R$ and to all $n$ subsequent responses, which is impossible by the group containing that endpoint. We have added at most $n+1$ distinct edges, and $P_7$ forces at least eight edges in the resulting family. Take $n=4$. The two stronger hypotheses in Theorem 2 imply $3c\ge k$ and $2c\ge k$, respectively, by the same lower bound on $c$. This proves all three assertions. $\square$

Let $u$ be the minimum number of additional edges needed to obtain a family containing $\mathcal A$ with transversal number greater than two. In this minimization the additional edges **may meet** $T$. We have

$$
2\le8-|\mathcal A|\le u\le5.
$$

For $X\subseteq T$ let $\Gamma_N(X)$ be the set of points of $N$ paired with some point of $X$ in a transversal of $\mathcal A$. Define $\Gamma_T$ in the reverse direction. All neighborhoods count distinct points.

## 7. Updating the endpoints after each choice

**Proposition 4.** For any list $R_1,\ldots,R_b$ of edges in $\mathcal H$ with $0\le b\le u-2$, recompute $S$ for $\mathcal A\cup\{R_1,\ldots,R_b\}$. Denote the resulting endpoints in $J$ by $T_b$ and those outside $J$ by $N_b$. Then

$$
|N_b|\ge(u-1-b)(\ell-|T_b|)+1. \tag{7}
$$

**Proof.** Adding edges can only remove pairs, so $T_b\subseteq T$. If (7) fails, partition $N_b$ into $u-1-b\ge1$ groups of size at most $\ell-|T_b|$. For each group take a response avoiding that group and $T_b$. A pair covering the entire list would need an endpoint in $T_b$ to meet $J$. The first of the new responses forces its other endpoint to be outside $J$, hence in $N_b$. Its own group excludes it. This contradicts minimality of $u$, even if some edges repeat. $\square$

When $1\le b<u$ and all $R_i$ avoid $T$, the surviving pairs give

$$
N_b=N\cap R_1\cap\cdots\cap R_b,\qquad T_b=\Gamma_T(N_b).
$$

Indeed every surviving pair uses an endpoint in $T$ and its partner must meet all the $R_i$. Conversely any point in the displayed intersection retains all its partners in $T$. For $b\le u-2$ this improves the lower bound $|N_b|\ge(u-1-b)c+1$ by $(u-1-b)|T\setminus T_b|$. For $b=u-1$ the basic bound $|N_b|\ge1$ still follows from minimality. The common point can depend on the entire list.

**Corollary 5 (neighborhood bound).** For $1\le b\le u-2$ and every $X\subseteq T$ with $|\Gamma_N(X)|\le bc$,

$$
\min\bigl(k,|N|-|\Gamma_N(X)|\bigr)
\ge (u-1-b)(c+|X|)+1. \tag{8}
$$

**Proof.** Partition $\Gamma_N(X)$ into $b$ groups of size at most $c$. Choose the $R_i$ to avoid $T$ and their respective groups. Then $N_b\subseteq R_1\cap(N\setminus\Gamma_N(X))$ and $T_b\cap X=\varnothing$. Substitution in (7) gives (8). $\square$

If $u=5$ then every response $R$ avoiding $T$ satisfies

$$
|R\cap N|\ge3\bigl(\ell-|\Gamma_T(R\cap N)|\bigr)+1.
$$

Taking $b=1$ in (8) shows that $|X|>(k-1)/3-c$ forces more than $c$ exterior neighbors. Since $4c\ge k$, it suffices to have $|X|\ge\lceil k/12\rceil$. For any nonempty $\mathcal C\subseteq\mathcal A$ take $X=T\setminus\bigcup\mathcal C$. Every exterior partner of such a point must lie in every member of $\mathcal C$. Hence

$$
\left|N\cap\bigcap\mathcal C\right|\le c
\quad\Longrightarrow\quad
\left|T\setminus\bigcup\mathcal C\right|\le (k-1)/3-c
\qquad (u=5).
$$

This consequence requires no upper bound on $|N|$.

## 8. Exchanging edges in a shortest extension

Choose an ordered extension $B_1,\ldots,B_u$ with no covering pair. Call a pair meeting $\mathcal A$ and missing precisely $B_i$ among the additional edges **private at** $i$. Among all extensions of length $u$ with no covering pair minimize lexicographically the numbers of private pairs at positions one and two, in that order. Write $W_i$ for the endpoints of the private pairs at $i$, and $D_{ij}$ for the endpoints of pairs meeting $\mathcal A$ and missing precisely $B_i,B_j$ among the additional edges.

**Proposition 6.** For every $i$, use $j=1$ if $i>1$ and $j=2$ if $i=1$. Then, simultaneously,

$$
Z_i=W_i\cup D_{ij}\subseteq S\setminus B_i,\qquad
|Z_i|\ge\tau(\mathcal H)-2. \tag{9}
$$

**Proof.** Each position has a private pair by minimality of $u$. If one point met all edges except $B_i$, adding a point of $B_i$ would cover the whole extension. Thus no private pair can reduce to a singleton on the retained edges.

Replace $B_i$ by any edge $R$ avoiding $Z_i$. A pair meeting all retained edges was private at $i$ and still misses $R$. Thus the new list has no covering pair and the private pairs at $i$ are unchanged. A private pair at $j$ after replacement must have previously missed either just $B_j$ or exactly $B_i,B_j$, and it must meet $R$. Avoidance of $D_{ij}$ eliminates the latter possibility. Losing even one old private pair at $j$ would therefore decrease the first count if $j=1$, or the second with the first fixed if $j=2$. Hence $R$ meets every private pair at $j$. For any fixed such pair, its endpoints together with $Z_i$ meet all of $\mathcal H$. This gives (9), with the containment immediate from the definitions. $\square$

For $u\ge3$ and every $B\in\mathcal H$ we also have

$$
|(B\cap N)\cup\Gamma_N(B\cap T)|\ge(u-2)c+1. \tag{10}
$$

Otherwise partition this union into $u-2$ groups of size at most $c$. Choose responses avoiding their groups and $T$. A pair covering $\mathcal A$ and the responses needs an endpoint in $T$ and another in $N$. To meet $B$, the exterior endpoint must lie in the partitioned union. This is impossible, yet only $u-1$ edges including $B$ were added.

Write $z=|S|-\ell+1$ and $e=|N|-(u-1)c-1\ge0$ by (7) at $b=0$. Then $z=(u-2)c+2+e$ and (9) gives $|S\cap B_i|\le z$ for every $i$. Subtracting $|N\cap B_i|\le z-|T\cap B_i|$ from (10) yields

$$
|\Gamma_N(B_i\cap T)\setminus B_i|
\ge |B_i\cap T|-1-e \qquad (u\ge3).
$$

The bound is positive only if $|B_i\cap T|>1+e$. All these conditions involve the same initial selection. No disjointness from $T$ was imposed on the minimizing extension.

## 9. Scope and formalization

A violation of the necessary conditions for $u=5$ would reduce the number of additional edges to at most four for that selection. We have no proof that such a violation must occur. Even two additional edges can leave eight edges in total. The argument does not give the seven-edge contradiction needed to settle Q1 for all families with a fixed positive excess.

The accompanying [Fano.lean](lean/Fano.lean) contains the finite contradiction (§§2–4, `finito`), the scalar bound (`cuantitativo`), and the existence of a selection satisfying the bound (`testigo_cuantitativo`). In Lean, `MinimoInterior` asserts a lower bound over all selections. Attainment is supplied separately. [Anclaje.lean](lean/Anclaje.lean) treats attainment (`minimo`), all minimizing selections (`todo_minimo`), and the extension bounds (`once`, `margen`). Sections 7–8 are written proofs.

**Project credit.** Fernando Moreno Ruiz directed the project. OpenAI Codex and its agents developed the proofs and wrote this manuscript. No claim of priority or independent human review is made.
