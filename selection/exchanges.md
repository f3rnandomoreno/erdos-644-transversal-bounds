# Exchanging one edge and coupling two replies in Erdős problem 644

Research directed by Fernando Moreno Ruiz. OpenAI Codex and its agents developed and wrote the arguments presented here. The sources of the earlier constructions and reductions are identified below. No priority claim is intended.

## 1. What the two arguments give

Let $H$ be a finite family of $k$-element sets, $k\ge 1$, on $V=\bigcup H$. A transversal meets every edge. Write $t=\tau(H)$ for its minimum cardinality and $\ell=t-1$. Property $P_r$ means that every subfamily of at most $r$ edges has a transversal of at most two points. Throughout, assume $P_7$ and $t>2$. A **reply** to a set $X$ is an edge of $H$ disjoint from $X$. Every $X$ of size at most $\ell$ has a reply, by definition of $t$.

[Question 1 of Erdős problem 644](https://www.erdosproblems.com/644) asks whether the largest possible transversal number under $P_7$, divided by $k$, tends to $3/4$. Call a subfamily with no transversal of at most two points a **witness**, and let $m$ be its minimum size over all of $H$. Thus $m\ge 8$ and $P_{m-1}$ holds throughout $H$. When $t>\lceil 3k/4\rceil+1$, we have $m\in\{8,9\}$ by the reduction proved in the appendix. This includes $t\ge(3/4+\varepsilon)k$ for every fixed $\varepsilon>0$ and all sufficiently large $k$.

We prove two restrictions.

* One can choose **one** minimum witness so that, at every position, certain pairs missing one or two edges have at least $t-2$ distinct endpoints. In particular its union has at least $k+t-1$ points.
* Four edges with a specified arrangement of their pairwise intersections force $m=8$ when $k=4d$ and $3d\le\ell<4d$. Under $P_7$ they also exclude a class of fifth edges, with a bound growing linearly in the excess over $3k/4$.

The second argument gives a sufficient condition for forcing two replies into a forbidden intersection interval. We prove an obstruction to meeting this condition with whole intersection classes. We do not obtain the selection needed to answer Question 1.

## 2. A simultaneous bound from one exchange

For an ordered witness $A=(E_1,\ldots,E_m)$, put $M_A(e)=\{i:e\cap E_i=\varnothing\}$ for each unordered pair $e$ of distinct points of $V$. Define

$$
\begin{aligned}
\mathcal P_i &= \{e:M_A(e)=\{i\}\}, & W_i&=\bigcup\mathcal P_i,\\
\mathcal D_{ij} &= \{e:M_A(e)=\{i,j\}\}, & D_{ij}&=\bigcup\mathcal D_{ij}\quad(i\ne j).
\end{aligned}
$$

The pairs in $\mathcal P_i$ are **private** to position $i$. There is at least one such pair. Indeed, the other $m-1$ edges have a transversal of at most two points. A single point meeting them could be supplemented by a point of $E_i$, which is impossible. Every pair meeting the other edges must miss $E_i$. Both endpoints are needed, hence both lie in $Y=\bigcup_i E_i$. A pair in $\mathcal D_{ij}$ may use a point outside $Y$ if its other endpoint meets all $m-2$ remaining edges. We keep the entire ground set $V$ in the definitions.

**Theorem 1.** Minimize $(|\mathcal P_1|,|\mathcal P_2|)$ lexicographically among all ordered witnesses of length $m$, allowing all permutations. For each $i$, take $j=1$ if $i\ne1$ and $j=2$ if $i=1$. Then, simultaneously for all $i$,

$$
Z_i=W_i\cup D_{ij},\qquad
Z_i\cup e\text{ is a transversal of }H\text{ for every } e\in\mathcal P_j,
\qquad |Z_i|\ge t-2. \tag{1}
$$

**Proof.** The minimum exists by finiteness. Replace $E_i$ by any $R\in H$ disjoint from $W_i$, keeping the order. The resulting list $A'$ remains a witness, since every pair meeting the retained edges lies in $\mathcal P_i$ and misses $R$. By minimality it has no repeated edge. Its private pairs at $i$ are unchanged. For $h\ne i$ the exact update is

$$
\mathcal P_h(A')=\{e\in\mathcal P_h(A)\cup\mathcal D_{ih}(A):e\cap R\ne\varnothing\}. \tag{2}
$$

Indeed, before inserting $R$ such a pair must miss precisely $h$ among the retained positions. If $i\ne 1$ the first coordinate cannot decrease. If $i=1$ the first coordinate is unchanged, so the second cannot decrease. Subtracting the surviving private pairs in (2) gives

$$
|\{e\in\mathcal P_j:e\cap R=\varnothing\}|
\le |\{e\in\mathcal D_{ij}:e\cap R\ne\varnothing\}|. \tag{3}
$$

Every $R$ avoiding $Z_i$ makes the right side zero and therefore meets every private pair of $j$. This proves the transversal assertion, and any one such pair gives the cardinality bound. $\square$

### Size of the union

First, $k\ge2$ since three distinct singletons would violate $P_7$. Also $t\le k$. This is immediate if all edges meet pairwise. Otherwise take disjoint edges $B,C$. Partition each into two parts as equally as possible. The four unions of one part from each edge contain every pair meeting both edges. For even $k$ each union has size $k$. For $k=2r+1$, only the union of the two larger parts exceeds $k$. Replace that union by two sets, splitting the larger part of $B$ into sizes $r$ and $1$ and adjoining the larger part of $C$ to each. The sizes are $k$ and $r+2\le k$. If $t>k$, replies to these at most five sets, together with $B,C$, contradict $P_7$.

**Corollary.** For the witness of Theorem 1, $|Y|\ge k+t-1$.

If two of its edges are disjoint, $|Y|\ge2k\ge k+t$. Otherwise no point meets $m-2$ of its edges, since a point in the intersection of the remaining two would complete a transversal. Thus $Z_i\subseteq Y\setminus E_i$ for all $i$, so $|Y|\ge k+t-2$. In case of equality, for every $i>1$ we have $Z_i=Y\setminus E_i$ and $|Z_i|=t-2$. By (1) every private pair of position 1 contributes two new points to $Z_i$. Thus $\varnothing\ne W_1\subseteq\bigcap_{i>1}E_i$, impossible. $\square$

### Two further tests on replies

Fix $i,j$ as in Theorem 1. For $W_i\subseteq X\subseteq V$ with $|X|<t$, let $b$ count the private pairs of $j$ contained in $X$. List the degrees of the points outside $X$ in the **full** graph $\mathcal D_{ij}$ in decreasing order $d_1,d_2,\ldots$, padding with zeros. Edges into $X$ count. For $q=\ell-|X|$,

$$
b\le\sum_{s=q+1}^{q+k}d_s. \tag{4}
$$

Indeed, enlarge $X$ by the $q$ highest-degree available points to form $X'$. A reply $R$ to $X'$ misses all $b$ pairs, and the sum of the degrees of its $k$ points bounds the right side of (3) from above. This proves (4).

For any three positions $I$, put $\mathcal G_I=\{e:M_A(e)\subseteq I\}$. The same reply $R$ works for every $I$ in the following test. For any $S\in H$, the edges outside $I$ together with $R,S$ occupy at most $m-1$ positions. By $P_{m-1}$ some pair meets them all, extending a singleton if necessary. This pair lies in $\mathcal G_I$, meets $S$ and meets $R$, so it is not contained in $X'$. Hence

$$
\bigcup\{e\in\mathcal G_I:e\not\subseteq X'\}
\quad\text{is a transversal of }H. \tag{5}
$$

When $i\notin I$ this uses the original $E_i$ and the replacement $R$ together. The pair may depend on $I,S$. The argument for (5) works for any $X'$ of size at most $\ell$. The exchange argument provides no guarantee that some $W_i$ fits within this budget.

## 3. Coupling replies after changing the third edge

The model is [Carlos Ibáñez Sánchez, *An exact value for the seven-edge transversal problem at uniformity twelve*, §4](https://github.com/Ovidio1988/Erdos-644-Transversals/blob/ddcf125da5e2d552d168c5869e3abdea1c480774/PROOF.md#4-the-coupled-case-336) ([review](https://erdosproblemaday.com/submission/3p82jp)). In his finite argument, row 69 forces a fourth edge $D$ so that $(A,B,C)$ and $(A,B,D)$ have the same ordered profile. Row 70 then allows complementary triples in one common six-point class and two distinct five-point subsets in the other. The remaining contributions lie in disjoint classes. Thus the replies intersect in exactly four points, whatever choices they make in the smaller classes. Both the forced traces and the earlier exclusion of four depend on the finite argument.

### What can be selected in general

For this paragraph and the interval argument assume $k\ge8$ and $2k/3\le\ell<k$. The upper restriction follows from $t\le k$. Choose $A\in H$ and take $B$ avoiding $\ell$ points of $A$, so $s=|A\cap B|\le k-\ell$. Select $k-\ell$ points of each of $A,B$, including their whole intersection in both selections. Their union has size $2(k-\ell)-s\le\ell$. A reply $C$ gives a triple with empty common intersection and all pairwise overlaps at most $\ell$. To obtain $D$, forbid $A\cap B$ and one point of each of $A,B,C$. The cost is at most $k-\ell+3\le\ell$ for $k\ge9$, and also for $k=8$ since then $\ell\ge6$. Thus $D$ differs from all three edges and $A\cap B\cap D=\varnothing$. This selection does not control equality of the two profiles.

Let $x$ be the minimum, over triples with empty common intersection, of their largest pairwise overlap. Then $1\le x\le\ell$, since three disjoint edges violate $P_7$. Put $h=2k-\ell-2x+1$. Every two edges $B_1,B_2$ satisfy

$$
|B_1\cap B_2|\notin(h,x). \tag{6}
$$

Indeed, for an overlap $s$ strictly between these endpoints, forbid the entire intersection and enough further points to forbid at least $k-x+1$ points of each edge. This costs $\max\{s,2(k-x+1)-s\}\le\ell$ by integrality. The reply gives a triple with empty common intersection and all overlaps below $x$. This contradicts minimality. Also $h\ge0$. If some overlap in a minimizing triple is below $x$, use (6) on it. Otherwise $2x\le k$ by disjointness of the two overlaps inside one edge. The interval may contain no integer.

### A cover of all transversals of four edges

Let $S\subseteq H$ have at most four edges. Suppose sets $L,M,P,Q\subseteq V$ satisfy the following condition for **every** transversal $T$ of $S$ of size at most two, including redundant endpoints and singletons.

$$
T\subseteq L\quad\text{or}\quad T\subseteq M\quad\text{or}\quad
T=\{p,q\}\text{ with }p\in P,\ q\in Q. \tag{7}
$$

For $S=\{A,B,C,D\}$ with empty fourfold intersection, one choice starts with

$$
\begin{aligned}
P&=A\cap B, &Q&=C\cap D,\\
L&=(A\cap C)\cup(B\cap D), &M&=(A\cap D)\cup(B\cap C).
\end{aligned}
$$

For each edge whose other three edges have a common point, add its private points (those in that edge alone) to either $L$ or $M$. To see (7), two points of degree two must have complementary incidences to cover all four edges. A point of degree three belongs to both $L$ and $M$. Its partner must meet the missing edge. A private partner has just been assigned, and a partner of degree at least two belongs to $L$ or $M$ unless its incidences are exactly $AB$ or $CD$. In that case the degree-three point contains the complementary pair of incidences, giving the last alternative in (7). No outside point can participate since there is no common point. Other choices, including partial classes, are allowed whenever (7) is checked.

**Theorem 2.** Fix $U\subseteq P$. Let $E,F,G\in H$ avoid, respectively,

$$
L\cup U,\qquad M\cup U,\qquad (P\setminus U)\cup Q. \tag{8}
$$

Every transversal of size at most two of $S\cup\{E,F,G\}$ has the form

$$
\{p,q\},\qquad p\in U\cap G,\quad q\in E\cap F\cap Q. \tag{9}
$$

Such a transversal exists by $P_7$. Indeed, $E,F$ eliminate the first two alternatives in (7). Only $p$ can meet $G$, so $p\in U\cap G$. Now $p$ misses both $E$ and $F$, forcing $q$ to meet both. For the geometric $P,Q$ above every pair in (9) conversely works, since $p$ meets $A,B$ and $q$ meets $C,D$. This converse need not follow from (7) alone. $\square$

Two consequences will be useful.

1. If $|(P\setminus U)\cup Q|\le\ell$, then **every** $E\in H$ avoiding $L\cup U$ satisfies

$$
t\le |(M\cup U)\cup(E\cap Q)|. \tag{10}
$$

Otherwise take $F$ avoiding the set on the right and $G$ avoiding the third set in (8). This contradicts (9).

2. Under $P_8$, applying that property with any further edge shows that $(U\cap G)\cup(E\cap F\cap Q)$ meets all of $H$. Consequently if all three sets in (8) and also $U\cup Q$ have size at most $\ell$, then $P_8$ fails. Indeed the three replies exist and their displayed union is contained in $U\cup Q$. Under $P_7$ this forces $m=8$. In particular the configuration excludes **global** minimum nine. Inclusion minimality of a particular nine-edge witness would not imply $P_8$.

### Four edges and a fifth edge at the scaled profile

Suppose $k=4d$, $3d\le\ell<4d$, and every point in the union of the four edges lies in exactly two of them. Assume the classes $AB,CD$ have size $2d$ each, and $AC,BD,AD,BC$ have size $d$ each, where $AB$ denotes $A\cap B$, and so on. This specifies all six classes. Without the degree-two assumption, equality of the two triple profiles alone would leave $CD$ undetermined.

Take the geometric sets above and $|U|=4d-\ell$ in $P$. The first two sets in (8) and $U\cup Q$ each have size $6d-\ell\le\ell$, and the third set has size $\ell$. Thus $m=8$. More generally a sufficient condition for these four budgets, writing $p=|P|$ and $q=|Q|$, is

$$
\max(0,p+q-\ell)\le\min(p,\ell-|L|,\ell-|M|,\ell-q).
$$

Take the left side as $|U|$ and bound each union by the sum of the sizes.

In the scaled profile, every $E\in H$ disjoint from $L$ satisfies

$$
|E\cap P|\le\ell-2d\quad\Longrightarrow\quad
|E\cap Q|\ge 2\ell-6d+1. \tag{11}
$$

Choose $U$ **after** seeing $E$. There are at least $4d-\ell$ available points in $P\setminus E$. Taking this many, the third budget in (8) holds and (10) gives $\ell+1\le 6d-\ell+|E\cap Q|$. This proves (11). The lower bound is at least $2\varepsilon k-1$ if $t\ge(3/4+\varepsilon)k$. Thus even a minimum witness of eight cannot contain these four edges and a fifth disjoint from $L$ with both $|E\cap P|\le\ell-2d$ and $|E\cap Q|\le 2\ell-6d$. We have no argument forcing such a fifth edge.

## 4. Can two replies be forced into the forbidden interval?

Assume the hypotheses of (6) and (7). Fix $U\subseteq P$ with $|(P\setminus U)\cup Q|\le\ell$. After seeing a reply $E$ to $L\cup U$, suppose one can choose $W\supseteq M\cup U$ with $|W|\le\ell$ and

$$
|(L\cup U)\cup(Q\setminus E)|+h\le\ell,
\qquad |E\setminus W|<x. \tag{12}
$$

Then **every** reply $F$ to $W$ has $h<|E\cap F|<x$. The upper bound counts all of $E\setminus W$, including points outside the four original edges. For the lower bound apply (10) to $F$ with $L,M$ interchanged. We obtain

$$
t\le |(L\cup U)\cup(F\cap Q)|
\le |(L\cup U)\cup(Q\setminus E)|+|E\cap F|.
$$

Now use $t=\ell+1$. Since a reply exists, (6) gives a contradiction. For a fixed $E$ the minimum cost of $W$ satisfying the second inequality in (12) is

$$
\max\bigl(|M\cup U|,\ k-x+1+|(M\cup U)\setminus E|\bigr).
$$

Indeed $W$ must contain $M\cup U$ and at least $k-x+1$ points of $E$. One need only add the missing number of such points.

### An obstruction for whole classes

Suppose every point of the four-edge union has degree two. Opposite classes have equal sizes, since adding the sizes of two edges and subtracting the sizes of the other two gives twice the difference of the corresponding opposite class sizes. Write $a,b,c$ for the sizes of $AB,AC,AD$, respectively. Then $a+b+c=k$ and $x\le\max(a,b,c)$ by the triple $A,B,C$.

**Proposition.** If $5\ell\le4k$, the geometric $L,M,P,Q$ with whole classes cannot satisfy the third budget in (8) and (12) with $|W|\le\ell$ and $h<x$, regardless of the proportions $a,b,c$.

**Proof.** Write $u=|U|$. The three necessary inequalities are

$$
2a\le\ell+u,\qquad 2c+u\le\ell,\qquad 2b+u+h\le\ell.
$$

From $h=2k-\ell-2x+1<x$ and $5\ell\le4k$ we have $3x>2k-\ell+1\ge3\ell/2+1$. Thus $x>\ell/2$. Since $h\ge0$, both $b,c\le\ell/2$, forcing $x\le a$. Adding the first two bounds gives $a+c\le\ell$, so $b\ge k-\ell$. Hence

$$
2b+u+h\ge 2(k-\ell)+(2a-\ell)+(2k-\ell-2a+1)
=4k+1-4\ell>\ell,
$$

a contradiction. $\square$

For the specific proportions $a=2d$, $b=c=d$, $k=4d$, one even has $h\ge d$. If $x>d$, apply (6) to the realized overlap $d$. Otherwise substitute $x\le d$ in the definition of $h$. The third budget requires $u\ge4d-\ell$, so $|L\cup U|+h\ge7d-\ell>\ell$ whenever $\ell<7k/8$. The obstruction concerns this interval argument. It does not exclude other ways to coordinate replies.

### A constant excess does not suffice for direct scaling

Use [Fon-Der-Flaass, Kostochka and Woodall, *Transversals in uniform hypergraphs with property (7,2)*, Theorem 1](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf#page=2) with parameter $3r$, $r\ge4$. For $k=12r$, take a ground set of size $21r+1$ and fix a subset $X$ of size $12r$. The cited theorem gives $P_7$ and $t=9r+1$ for the family of all $k$-sets meeting $X$ in an odd number of points. Its seven-distinct-edge assertion implies our convention by extending shorter lists of distinct edges to seven. There are already more than seven choices obtained by replacing one point of $X$ with a point outside it.

Delete edges while preserving $t$ until the family is **critical**, meaning that deleting any further edge decreases $t$. Property $P_7$ persists. Every region of $12r+1$ points still contains an edge, because its complement has size $t-1$.

* An empty-common-intersection triple with overlaps $3r,3r,6r$ would need $36r-12r=24r$ points by inclusion-exclusion.
* An overlap of exactly $4r$ does occur. For $y\notin X$, an edge $E$ in $X\cup\{y\}$ must replace some $z\in X$ by $y$, by parity. Form a region from $4r$ points of $E\cap X$, the point $z$, and $8r$ points outside $X$ distinct from $y$. It contains an edge $F$. The region has $4r+1$ points of $X$, so parity forces the one point omitted by $F$ to be outside $X$. Thus $|E\cap F|=4r$.

This refutes direct scaling under the weaker assumption $t>3k/4$. Here $t-3k/4=1$, so it gives no counterexample with a fixed positive linear excess.

### The missing selection

For each $\varepsilon>0$, does there exist $k_0$ such that for every $k\ge k_0$ and every finite critical $k$-uniform $H$ with $P_7$ and $t\ge(3/4+\varepsilon)k$, one can choose four distinct edges $A,B,C,D$ with $A\cap B\cap C=A\cap B\cap D=\varnothing$, a cover (7) of those edges, and $U\subseteq P$ with all three costs in (8) at most $\ell$, such that **for every** reply $E$ to $L\cup U$ **there exists** $W(E)\supseteq M\cup U$ of size at most $\ell$ satisfying (12)?

Even one provably available favorable $E$ would suffice. What is missing is the selection of a cover and an affordable request producing such an $E$. The proposition rules out the stated route using whole classes at degree two in its range. It leaves open partial classes satisfying the full condition (7) and other incidence patterns.

## Appendix. Why the minimum is eight or nine at fixed positive excess

We give the uniform case of the [nine-edge reduction in *Degree bounded selections*](https://erdosproblems.ai/wiki/research/erdos_644/degree_bounded_selections#a-nine-edge-witness-at-the-three-quarter-threshold). For related exchanges see [*Six row exchanges*](https://erdosproblems.ai/wiki/research/erdos_644/six_row_exchanges).

Put $T=\lceil3k/4\rceil$, $v=\lfloor5k/8\rfloor$ and assume $t>T+1$. There is a triple with empty common intersection and pairwise overlaps at most $v$. Indeed, if every pair overlaps in more than $v$ points, any $k-v$ points of one edge hit all edges. Otherwise choose two edges whose intersection has size $s\le v$. Forbid that intersection and $\max(0,k-s-v)$ further points in each difference. The cost is at most $\max(v,2(k-v))\le T+1$, since $2\lceil3k/8\rceil\le\lceil3k/4\rceil+1$. A reply completes the triple.

Index the edges by $1,2,3$. Write $B_i$ for the intersection of the other two edges and $C_i$ for the points private to edge $i$. Let $p_i=|B_i|$, $q_i=|C_i|$, $s=\sum_i p_i$ and $d_i=p_i+q_i$. Reindex so $p_1\ge p_2\ge p_3$. Then $q_i=k-s+p_i$. The pairs hitting the triple join different $B_i$ classes or join $B_i$ to $C_i$.

We cover every such pair by at most six sets, each of size at most $T+1$. First use at most two auxiliary sets of size at most $T$. Whenever one contains points of $C_i$, include all of $B_i$ in that set. Let $R_i$ be the remaining part of $C_i$ and $N=s+\sum_i|R_i|$. The following choices give $N\le2T$.

1. If $p_1\le k/2$ and $d_2\le T$, take $B_2\cup C_2$ and $B_3\cup C_3$. Both fit since $d_3\le d_2$. Then $N=k+p_1\le2T$.
2. If $p_1\le k/2$ and $d_2>T$, start with $B_2$ and $B_1\cup B_3$. The latter has size $k+p_2-d_2\le3k/2-T\le T$. Fill both to $T$ from the corresponding private classes, possible since $d_2>T$ and $d_1+d_3=2k-2p_2\ge k$. This removes $2T-s$ private points from a union of size $3k-s$, leaving $N=3k-2T\le2T$.
3. If $p_1>k/2$ and $p_2+p_3\le3k/4$, start with $B_1$ and $B_2\cup B_3$. Both fit. Since $d_1=k+p_1-p_2-p_3>3k/4$ and $d_2+d_3=2k-2p_1\ge3k/4$ by $p_1\le v$, each can again be filled to $T$. Thus $N=3k-2T$.
4. Otherwise take $B_1$ and as many points of $C_1$ as fit in a single set of size $T$. If all fit then $N=2k-p_1\le2T$. If some remain then $N=3k-p_2-p_3-T\le2T$.

Finally group the remaining points into $B_i\cup R_{i-1}$ cyclically. Every uncovered candidate pair crosses groups. Assign a different perfect matching of $K_4$ to each group. Split that group into two balanced parts and label each part by one of the two edges of its matching. At each vertex of $K_4$ collect all parts whose labels contain it. Edges from distinct perfect matchings always intersect, so these four sets cover every remaining pair. Each set has size at most $\lceil N/2\rceil+1\le T+1$, since rounding up three halves costs at most one beyond rounding up their sum.

Replies to these at most six sets, together with the original triple, form a witness. Any transversal of at most two points would be a candidate pair and would miss the reply to a set containing it. Coincident replies only reduce the size. Thus $m\le9$, as asserted. $\square$

## Formal scope

* [Intercambio.lean](lean/Intercambio.lean) proves the exchange identities and balance, constructs the global minimum and proves the simultaneous conclusion (1) in `Erdos644.IntercambioPrivadas.testigo`. This construction uses $P_7$ and $t>2$ and needs no uniformity or upper bound on $m$.
* [Acople.lean](lean/Acople.lean) takes (7) as `Grafo`. The results `supervivientes`, `cruce`, `coste`, `ocho` and `exclusion` establish the necessary form (9), the forced intersection in $Q$, (10) and the $P_8$ consequences. The theorem `quinta` chooses $U$ after $E$ for (11). The theorem `intervalo` proves the interval inequalities for an arbitrary set $E$ and a given real reply $F$ avoiding $W$. The theorem `barrera` proves the arithmetic contradiction under the displayed numerical hypotheses.
* The union bound, (4)–(6), the geometric verification of (7), the reverse inclusion for (9), the selection and budget calculations outside those Lean statements, the parity example and the appendix are written arguments. The Lean files do not establish the missing selection or settle the asymptotic question.
