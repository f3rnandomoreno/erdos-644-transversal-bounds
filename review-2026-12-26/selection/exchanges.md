# Exchanging one edge and coupling two replies in Erdős problem 644 · Annotated edition

Research directed by Fernando Moreno Ruiz. OpenAI Codex and its agents developed and wrote the arguments presented here. The sources of the earlier constructions and reductions are identified below. No priority claim is intended.

[Guide and replay](README.md) · [Unannotated paper](../../selection/exchanges.md) · [Fixed initial family](selection.md)

This edition retains the original arguments and numbering. The inset notes below identify the scope of each declaration. **Lean** refers to checked statements, **Written** to deductions in the manuscript or the added details here, **External** to an attributed input, and **Open** to a missing existence argument. Short names refer to `Erdos644.IntercambioPrivadas` in §2 and `Erdos644.Acople` in §§3–4. A declaration used in a proof may be more general than the surrounding paper.

## 1. What the two arguments give

Let $H$ be a finite family of $k$-element sets, $k\ge 1$, on $V=\bigcup H$. A transversal meets every edge. Write $t=\tau(H)$ for its minimum cardinality and $\ell=t-1$. Property $P_r$ means that every subfamily of at most $r$ edges has a transversal of at most two points. Throughout, assume $P_7$ and $t>2$. A **reply** to a set $X$ is an edge of $H$ disjoint from $X$. Every $X$ of size at most $\ell$ has a reply, by definition of $t$.

> **Lean · conventions.** [`Erdos644.IsTransversal`, `P7`, `tau` and `IsUniform`](../../selection/lean/Erdos644/Defs.lean#L26-L42) use finite sets, with cardinality at most two for the local property. [`Erdos644.tau_le_card` and `exists_reply`](../../selection/lean/Erdos644/Defs.lean#L51-L66) give the size lower bound for each transversal and a real edge avoiding any set of size strictly below $t$. Here $t=\ell+1$. The Lean ambient type can be larger than $\bigcup H$. For the paper take exactly that finite ground set, especially when checking every redundant partner in (7).

[Question 1 of Erdős problem 644](https://www.erdosproblems.com/644) asks whether the largest possible transversal number under $P_7$, divided by $k$, tends to $3/4$. Call a subfamily with no transversal of at most two points a **witness**, and let $m$ be its minimum size over all of $H$. Thus $m\ge 8$ and $P_{m-1}$ holds throughout $H$. When $t>\lceil 3k/4\rceil+1$, we have $m\in\{8,9\}$ by the reduction proved in the appendix. This includes $t\ge(3/4+\varepsilon)k$ for every fixed $\varepsilon>0$ and all sufficiently large $k$.

We prove two restrictions.

* One can choose **one** minimum witness so that, at every position, certain pairs missing one or two edges have at least $t-2$ distinct endpoints. In particular its union has at least $k+t-1$ points.
* Four edges with a specified arrangement of their pairwise intersections force $m=8$ when $k=4d$ and $3d\le\ell<4d$. Under $P_7$ they also exclude a class of fifth edges, with a bound growing linearly in the excess over $3k/4$.

The second argument gives a sufficient condition for forcing two replies into a forbidden intersection interval. We prove an obstruction to meeting this condition with whole intersection classes. We do not obtain the selection needed to answer Question 1.

> **Scope of the summary.** [`IntercambioPrivadas.testigo`](../../selection/lean/Intercambio.lean#L365-L369) constructs the global minimum and proves (1). The union bound and the upper bound nine are written. The latter applies as soon as $\varepsilon k>2$, since $\lceil3k/4\rceil+1\le3k/4+2$. The scaled conclusions combine a written graph cover and cost calculation with [`Acople.exclusion`](../../selection/lean/Acople.lean#L94-L97) and [`Acople.quinta`](../../selection/lean/Acople.lean#L139-L143). The condition in §4 is sufficient only.

## 2. A simultaneous bound from one exchange

For an ordered witness $A=(E_1,\ldots,E_m)$, put $M_A(e)=\{i:e\cap E_i=\varnothing\}$ for each unordered pair $e$ of distinct points of $V$. Define

$$
\begin{aligned}
\mathcal P_i &= \{e:M_A(e)=\{i\}\}, & W_i&=\bigcup\mathcal P_i,\\
\mathcal D_{ij} &= \{e:M_A(e)=\{i,j\}\}, & D_{ij}&=\bigcup\mathcal D_{ij}\quad(i\ne j).
\end{aligned}
$$

> **Lean · index set.** [`terreno` through `Z`](../../selection/lean/Intercambio.lean#L17-L43) use a finite index type. `Reales` means that each entry belongs to $H$. `Malo` means no transversal of size at most two for the image of the list. `privadas` and `dobles` are unordered two-element subsets of the whole ground set. In particular a pair missing two positions is retained even if only one endpoint meets retained edges.

The pairs in $\mathcal P_i$ are **private** to position $i$. There is at least one such pair. Indeed, the other $m-1$ edges have a transversal of at most two points. A single point meeting them could be supplemented by a point of $E_i$, which is impossible. Every pair meeting the other edges must miss $E_i$. Both endpoints are needed, hence both lie in $Y=\bigcup_i E_i$. A pair in $\mathcal D_{ij}$ may use a point outside $Y$ if its other endpoint meets all $m-2$ remaining edges. We keep the entire ground set $V$ in the definitions.

> **Lean · deletion.** [`privada_de_resto`](../../selection/lean/Intercambio.lean#L64-L66) takes a real bad list, nonempty deleted edge and a set of size at most two hitting every retained position. It proves membership in `privadas`. [`existe_privada`](../../selection/lean/Intercambio.lean#L225-L226) supplies existence using [`Menores H m`](../../selection/lean/Intercambio.lean#L222-L223), which says that **every** subfamily of $H$ of cardinality below $m$ has such a transversal. **Written.** To localize both endpoints further to $Y$, discard any point outside $Y$. The resulting singleton would cover all retained edges, contrary to the supplement argument. For a double omission a single added point need not hit both missing edges.

**Theorem 1.** Minimize $(|\mathcal P_1|,|\mathcal P_2|)$ lexicographically among all ordered witnesses of length $m$, allowing all permutations. For each $i$, take $j=1$ if $i\ne1$ and $j=2$ if $i=1$. Then, simultaneously for all $i$,

$$
Z_i=W_i\cup D_{ij},\qquad
Z_i\cup e\text{ is a transversal of }H\text{ for every } e\in\mathcal P_j,
\qquad |Z_i|\ge t-2. \tag{1}
$$

> **Lean · (1).** [`testigo`](../../selection/lean/Intercambio.lean#L365-L369) assumes precisely $P_7$ and $2<\tau(H)$ beyond the ambient finite-set conventions. It obtains $m\ge8$, `Menores H m`, an injective real bad list indexed by `Fin m` and distinct positions $a,b$ satisfying [`LexDos`](../../selection/lean/Intercambio.lean#L265-L269) and [`Simultaneo`](../../selection/lean/Intercambio.lean#L315-L318). Name these two positions 1 and 2. `LexDos` compares against **all** real bad lists of that length, so permutations are included. [`existe_lex`](../../selection/lean/Intercambio.lean#L279-L280) needs just one real bad list to minimize at given positions. [`simultaneo`](../../selection/lean/Intercambio.lean#L320-L322) applies to any such lexicographic minimizer with nonempty entries, `Menores` and distinct $a,b$. Neither uniformity nor an upper bound on $m$ enters.

**Proof.** The minimum exists by finiteness. Replace $E_i$ by any $R\in H$ disjoint from $W_i$, keeping the order. The resulting list $A'$ remains a witness, since every pair meeting the retained edges lies in $\mathcal P_i$ and misses $R$. By minimality it has no repeated edge. Its private pairs at $i$ are unchanged. For $h\ne i$ the exact update is

$$
\mathcal P_h(A')=\{e\in\mathcal P_h(A)\cup\mathcal D_{ih}(A):e\cap R\ne\varnothing\}. \tag{2}
$$

> **Lean · replacement and (2).** For a real bad list and nonempty $E_i$, disjointness of $R$ from $W_i$ suffices for [`conserva`](../../selection/lean/Intercambio.lean#L98-L99) and [`fijas`](../../selection/lean/Intercambio.lean#L109-L111). These preserve badness and the private pairs at $i$, respectively. Membership $R\in H$ keeps the new list real. [`sin_repeticiones`](../../selection/lean/Intercambio.lean#L348-L349) then uses `Menores` and badness for injectivity. [`identidad`](../../selection/lean/Intercambio.lean#L128-L131) itself only needs different positions, for arbitrary list and replacement.

Indeed, before inserting $R$ such a pair must miss precisely $h$ among the retained positions. If $i\ne 1$ the first coordinate cannot decrease. If $i=1$ the first coordinate is unchanged, so the second cannot decrease. Subtracting the surviving private pairs in (2) gives

$$
|\{e\in\mathcal P_j:e\cap R=\varnothing\}|
\le |\{e\in\mathcal D_{ij}:e\cap R\ne\varnothing\}|. \tag{3}
$$

Every $R$ avoiding $Z_i$ makes the right side zero and therefore meets every private pair of $j$. This proves the transversal assertion, and any one such pair gives the cardinality bound. $\square$

> **Lean · (3) and conclusion.** [`comparacion`](../../selection/lean/Intercambio.lean#L292-L294) uses a real bad list, nonempty $E_i$ and `LexDos` to give [`MinIntercambio`](../../selection/lean/Intercambio.lean#L179-L181) at the indicated $j$. For any real replacement preserving badness, hitting even one old private pair at $i$ would give a covering pair of the new list. Thus the comparison also works when changing the first position. For a real bad list with nonempty $E_i$, $i\ne j$ and that local comparison, [`balance`](../../selection/lean/Intercambio.lean#L184-L188) gives (3) for every $R\in H$ avoiding $W_i$. [`transversal`](../../selection/lean/Intercambio.lean#L197-L199) gives (1) for each private pair at $j$, whether or not an edge avoids $Z_i$. [`cota`](../../selection/lean/Intercambio.lean#L239-L241) adds nonemptiness of all entries and `Menores` to obtain the cardinality bound.

### Size of the union

First, $k\ge2$ since three distinct singletons would violate $P_7$. Also $t\le k$. This is immediate if all edges meet pairwise. Otherwise take disjoint edges $B,C$. Partition each into two parts as equally as possible. The four unions of one part from each edge contain every pair meeting both edges. For even $k$ each union has size $k$. For $k=2r+1$, only the union of the two larger parts exceeds $k$. Replace that union by two sets, splitting the larger part of $B$ into sizes $r$ and $1$ and adjoining the larger part of $C$ to each. The sizes are $k$ and $r+2\le k$. If $t>k$, replies to these at most five sets, together with $B,C$, contradict $P_7$.

> **Written · $t\le k$.** For $k=1$, $t>2$ would already require three distinct singleton edges. For disjoint $B,C$, every candidate pair must take one point from each. In the odd case $r\ge1$ gives $r+2\le2r+1$. Splitting just one rectangle as described covers all candidates by at most five requests. Any candidate lies wholly in one request and misses its reply. The two starting edges and at most five replies contradict $P_7$.

**Corollary.** For the witness of Theorem 1, $|Y|\ge k+t-1$.

If two of its edges are disjoint, $|Y|\ge2k\ge k+t$. Otherwise no point meets $m-2$ of its edges, since a point in the intersection of the remaining two would complete a transversal. Thus $Z_i\subseteq Y\setminus E_i$ for all $i$, so $|Y|\ge k+t-2$. In case of equality, for every $i>1$ we have $Z_i=Y\setminus E_i$ and $|Z_i|=t-2$. By (1) every private pair of position 1 contributes two new points to $Z_i$. Thus $\varnothing\ne W_1\subseteq\bigcap_{i>1}E_i$, impossible. $\square$

> **Written · equality case.** Under pairwise intersection of the witness edges, a point outside $Y$ in a double omission would leave one point covering the remaining $m-2$ edges. Thus every $Z_i$ lies in $Y\setminus E_i$. Equality at $k+t-2$ would force equality of these sets for every $i$. For $i>1$, (1) gives $t\le|Z_i\cup e|\le t$ for every private pair $e$ of position 1. Hence $e$ is disjoint from $Z_i$ and contained in $E_i$. One endpoint together with any point of $E_1$ would hit all $m$ edges.

### Two further tests on replies

Fix $i,j$ as in Theorem 1. For $W_i\subseteq X\subseteq V$ with $|X|<t$, let $b$ count the private pairs of $j$ contained in $X$. List the degrees of the points outside $X$ in the **full** graph $\mathcal D_{ij}$ in decreasing order $d_1,d_2,\ldots$, padding with zeros. Edges into $X$ count. For $q=\ell-|X|$,

$$
b\le\sum_{s=q+1}^{q+k}d_s. \tag{4}
$$

Indeed, enlarge $X$ by the $q$ highest-degree available points to form $X'$. A reply $R$ to $X'$ misses all $b$ pairs, and the sum of the degrees of its $k$ points bounds the right side of (3) from above. This proves (4).

> **Written · (4).** Since the entire ground set is a transversal, $|V|\ge t$ and $q$ further points are available. The reply to $X'$ lies outside $X'$ and provides $k$ distinct remaining vertices. The number of doubles it hits is at most the sum of their full degrees, which is at most the next $k$ entries after the $q$ deleted ones. Double counting an internal edge only weakens this upper bound. All $b$ private pairs contained in $X$ are missed. Apply (3).

For any three positions $I$, put $\mathcal G_I=\{e:M_A(e)\subseteq I\}$. The same reply $R$ works for every $I$ in the following test. For any $S\in H$, the edges outside $I$ together with $R,S$ occupy at most $m-1$ positions. By $P_{m-1}$ some pair meets them all, extending a singleton if necessary. This pair lies in $\mathcal G_I$, meets $S$ and meets $R$, so it is not contained in $X'$. Hence

$$
\bigcup\{e\in\mathcal G_I:e\not\subseteq X'\}
\quad\text{is a transversal of }H. \tag{5}
$$

When $i\notin I$ this uses the original $E_i$ and the replacement $R$ together. The pair may depend on $I,S$. The argument for (5) works for any $X'$ of size at most $\ell$. The exchange argument provides no guarantee that some $W_i$ fits within this budget.

> **Written · (5).** For each affordable $X'$ first fix one real reply $R$. For each $I,S$, $m-3+2=m-1$ gives the required transversal by `Menores`. It is nonempty since $R$ is present, and a singleton can be enlarged inside $V$ since $|V|\ge t>2$. Its point hitting $R$ certifies escape from $X'$, while possibly another point hits $S$. This proves the union claim with $R$ fixed. The degree ordering from (4) is unnecessary.

## 3. Coupling replies after changing the third edge

The model is [Carlos Ibáñez Sánchez, *An exact value for the seven-edge transversal problem at uniformity twelve*, §4](https://github.com/Ovidio1988/Erdos-644-Transversals/blob/ddcf125da5e2d552d168c5869e3abdea1c480774/PROOF.md#4-the-coupled-case-336) ([review](https://erdosproblemaday.com/submission/3p82jp)). In his finite argument, row 69 forces a fourth edge $D$ so that $(A,B,C)$ and $(A,B,D)$ have the same ordered profile. Row 70 then allows complementary triples in one common six-point class and two distinct five-point subsets in the other. The remaining contributions lie in disjoint classes. Thus the replies intersect in exactly four points, whatever choices they make in the smaller classes. Both the forced traces and the earlier exclusion of four depend on the finite argument.

> **External · finite model.** The cited §4 assumes the exclusions available before row 69. In the source order the surviving counts are $(0,0,0,3,3,6)$ and $(0,0,3,2,2,5)$. Each sums to twelve, ruling out outside points. Two distinct five-subsets of a six-set omit different single points and intersect in four. The complementary triples and disjoint remaining classes add nothing. These finite trace constraints and the earlier exclusion are outside the 54 declarations. No such input is used to prove (6)–(12).

### What can be selected in general

For this paragraph and the interval argument assume $k\ge8$ and $2k/3\le\ell<k$. The upper restriction follows from $t\le k$. Choose $A\in H$ and take $B$ avoiding $\ell$ points of $A$, so $s=|A\cap B|\le k-\ell$. Select $k-\ell$ points of each of $A,B$, including their whole intersection in both selections. Their union has size $2(k-\ell)-s\le\ell$. A reply $C$ gives a triple with empty common intersection and all pairwise overlaps at most $\ell$. To obtain $D$, forbid $A\cap B$ and one point of each of $A,B,C$. The cost is at most $k-\ell+3\le\ell$ for $k\ge9$, and also for $k=8$ since then $\ell\ge6$. Thus $D$ differs from all three edges and $A\cap B\cap D=\varnothing$. This selection does not control equality of the two profiles.

> **Written · first selection.** The first request leaves $s\le k-\ell\le\ell$. The second has size at most $2(k-\ell)\le\ell$ and its reply intersects each old edge in at most $\ell<k$, so the three edges are distinct. For the last request $2\ell-k\ge k/3\ge3$ when $k\ge9$, with $k=8$ handled separately. It forbids a point of each of the three edges. Only the two empty triple intersections are guaranteed for the resulting quadruple.

Let $x$ be the minimum, over triples with empty common intersection, of their largest pairwise overlap. Then $1\le x\le\ell$, since three disjoint edges violate $P_7$. Put $h=2k-\ell-2x+1$. Every two edges $B_1,B_2$ satisfy

$$
|B_1\cap B_2|\notin(h,x). \tag{6}
$$

Indeed, for an overlap $s$ strictly between these endpoints, forbid the entire intersection and enough further points to forbid at least $k-x+1$ points of each edge. This costs $\max\{s,2(k-x+1)-s\}\le\ell$ by integrality. The reply gives a triple with empty common intersection and all overlaps below $x$. This contradicts minimality. Also $h\ge0$. If some overlap in a minimizing triple is below $x$, use (6) on it. Otherwise $2x\le k$ by disjointness of the two overlaps inside one edge. The interval may contain no integer.

> **Written · (6).** The minimum defining $x$ exists by the preceding construction and finiteness. If $h<s<x$, the intersection and the requests in the two differences cost $s+2\max(0,k-x+1-s)$. The first branch $s$ is below $x\le\ell$. For the other, integrality gives $s\ge h+1=2(k-x+1)-\ell$. The reply therefore exists and has overlaps at most $x-1$ with both edges. To see $h\ge0$, any realized overlap strictly below $x$ must now be at most $h$. If none occurs in the minimizing triple then $2x\le k$ gives $h\ge k-\ell+1$. This last check allows $h$ to be used as a natural number in Lean.

### A cover of all transversals of four edges

Let $S\subseteq H$ have at most four edges. Suppose sets $L,M,P,Q\subseteq V$ satisfy the following condition for **every** transversal $T$ of $S$ of size at most two, including redundant endpoints and singletons.

$$
T\subseteq L\quad\text{or}\quad T\subseteq M\quad\text{or}\quad
T=\{p,q\}\text{ with }p\in P,\ q\in Q. \tag{7}

> **Lean · (7) is an input.** [`Grafo`](../../selection/lean/Acople.lean#L10-L12) requires the displayed alternatives for every transversal of size at most two on the ambient type. The expression $\{p,q\}$ permits equality. No disjoint partition or size bound on the four classes is part of this definition. [`P8`](../../selection/lean/Acople.lean#L14-L15) quantifies over all subfamilies of at most eight edges.
$$

For $S=\{A,B,C,D\}$ with empty fourfold intersection, one choice starts with

$$
\begin{aligned}
P&=A\cap B, &Q&=C\cap D,\\
L&=(A\cap C)\cup(B\cap D), &M&=(A\cap D)\cup(B\cap C).
\end{aligned}
$$

For each edge whose other three edges have a common point, add its private points (those in that edge alone) to either $L$ or $M$. To see (7), two points of degree two must have complementary incidences to cover all four edges. A point of degree three belongs to both $L$ and $M$. Its partner must meet the missing edge. A private partner has just been assigned, and a partner of degree at least two belongs to $L$ or $M$ unless its incidences are exactly $AB$ or $CD$. In that case the degree-three point contains the complementary pair of incidences, giving the last alternative in (7). No outside point can participate since there is no common point. Other choices, including partial classes, are allowed whenever (7) is checked.

> **Written · geometry for (7).** With no common point, a covering pair has two distinct endpoints in the union. Neither has degree zero. If both have degree at most two, both have degree two and the incident edge sets partition the four positions. The three partitions give the three alternatives. Otherwise a degree-three point is in both $L$ and $M$. A partner of degree one must lie in the missing edge, whose opposite triple has this common point. If the partner is exactly of type $AB$ or $CD$, the degree-three point contains the opposite pair of incidences. This exhausts all cases. Taking a proper subset of a class requires checking the alternatives again.

**Theorem 2.** Fix $U\subseteq P$. Let $E,F,G\in H$ avoid, respectively,

$$
L\cup U,\qquad M\cup U,\qquad (P\setminus U)\cup Q. \tag{8}
$$

Every transversal of size at most two of $S\cup\{E,F,G\}$ has the form

$$
\{p,q\},\qquad p\in U\cap G,\quad q\in E\cap F\cap Q. \tag{9}
$$

Such a transversal exists by $P_7$. Indeed, $E,F$ eliminate the first two alternatives in (7). Only $p$ can meet $G$, so $p\in U\cap G$. Now $p$ misses both $E$ and $F$, forcing $q$ to meet both. For the geometric $P,Q$ above every pair in (9) conversely works, since $p$ meets $A,B$ and $q$ meets $C,D$. This converse need not follow from (7) alone. $\square$

> **Lean · (8)–(9).** [`supervivientes`](../../selection/lean/Acople.lean#L17-L21) requires `Grafo`, the three disjointness conditions, and an actual transversal of size at most two of the augmented family. It imposes no cost or membership conditions and needs no $P_7$ or $U\subseteq P$. For the paper $S\subseteq H$, $|S|\le4$ and the three real replies permit $P_7$ by $4+3\le7$. Given $P_7$, this size and membership condition on $S$, `Grafo`, and real $E,F$ with the first two avoidances, [`cruce`](../../selection/lean/Acople.lean#L53-L55) only requires the third cost below $t$. It chooses $G$ and concludes $E\cap F\cap Q\ne\varnothing$.
>
> **Written · converse.** For the geometric $P,Q$, $U\subseteq P$ ensures $p$ hits $A,B$ and $G$, and $q$ hits $C,D,E,F$. For a counterexample to the converse from (7) alone, take disjoint two-sets $A,B$, new points $v,w$, $S=\{A,B\}$, $P=U=A\cup\{v\}$, $Q=B\cup\{w\}$ and $L=M=\varnothing$. Every covering pair of $S$ takes one point from each edge. Choose $a\in A,b\in B$, $G=\{a,v\}$ and $E=F=\{b,w\}$. The avoidances hold and $\{v,w\}$ has form (9) but misses $S$. This tests only the logical converse of the cover implication.

Two consequences will be useful.

1. If $|(P\setminus U)\cup Q|\le\ell$, then **every** $E\in H$ avoiding $L\cup U$ satisfies

$$
t\le |(M\cup U)\cup(E\cap Q)|. \tag{10}
$$

Otherwise take $F$ avoiding the set on the right and $G$ avoiding the third set in (8). This contradicts (9).

> **Lean · (10).** [`coste`](../../selection/lean/Acople.lean#L62-L65) requires $P_7$, $S\subseteq H$, $|S|\le4$, `Grafo`, real $E$ avoiding $L\cup U$, and the third request of size below $t$. It gives the union cost for **every** such $E$. No bound on the first or second request is needed once $E$ is supplied.

2. Under $P_8$, applying that property with any further edge shows that $(U\cap G)\cup(E\cap F\cap Q)$ meets all of $H$. Consequently if all three sets in (8) and also $U\cup Q$ have size at most $\ell$, then $P_8$ fails. Indeed the three replies exist and their displayed union is contained in $U\cup Q$. Under $P_7$ this forces $m=8$. In particular the configuration excludes **global** minimum nine. Inclusion minimality of a particular nine-edge witness would not imply $P_8$.

> **Lean · the eighth edge.** [`ocho`](../../selection/lean/Acople.lean#L74-L90) assumes $P_8$, $S\subseteq H$, $|S|\le4$, `Grafo` and three real replies avoiding (8). Its conclusion is the size lower bound $t$ for the displayed union. Its proof establishes transversality by testing each extra edge. [`exclusion`](../../selection/lean/Acople.lean#L94-L103) takes only the hypotheses on $S$, `Grafo` and the four strict size bounds below $t$, and concludes $\neg P_8$. **Written.** With $P_7$ this means exactly $m=8$. It locates an obstruction in $H$ without requiring a previously chosen witness to contain these edges.

### Four edges and a fifth edge at the scaled profile

Suppose $k=4d$, $3d\le\ell<4d$, and every point in the union of the four edges lies in exactly two of them. Assume the classes $AB,CD$ have size $2d$ each, and $AC,BD,AD,BC$ have size $d$ each, where $AB$ denotes $A\cap B$, and so on. This specifies all six classes. Without the degree-two assumption, equality of the two triple profiles alone would leave $CD$ undetermined.

Take the geometric sets above and $|U|=4d-\ell$ in $P$. The first two sets in (8) and $U\cup Q$ each have size $6d-\ell\le\ell$, and the third set has size $\ell$. Thus $m=8$. More generally a sufficient condition for these four budgets, writing $p=|P|$ and $q=|Q|$, is

$$
\max(0,p+q-\ell)\le\min(p,\ell-|L|,\ell-|M|,\ell-q).
$$

Take the left side as $|U|$ and bound each union by the sum of the sizes.

> **Written · plugging costs into `exclusion`.** Degree two makes the six classes disjoint. Thus $|L|=|M|=|P|=|Q|=2d$. With $u=4d-\ell$ we have $0<u\le d$, the third request costs $4d-u$, and each other request costs $2d+u$. In the general inequality take $u$ equal to its left side. The upper bounds on $u$ allow the choice and pay for three requests. The lower bound pays for $p-u+q$. Overlaps of the sets can reduce those costs.

In the scaled profile, every $E\in H$ disjoint from $L$ satisfies

$$
|E\cap P|\le\ell-2d\quad\Longrightarrow\quad
|E\cap Q|\ge 2\ell-6d+1. \tag{11}
$$

Choose $U$ **after** seeing $E$. There are at least $4d-\ell$ available points in $P\setminus E$. Taking this many, the third budget in (8) holds and (10) gives $\ell+1\le 6d-\ell+|E\cap Q|$. This proves (11). The lower bound is at least $2\varepsilon k-1$ if $t\ge(3/4+\varepsilon)k$. Thus even a minimum witness of eight cannot contain these four edges and a fifth disjoint from $L$ with both $|E\cap P|\le\ell-2d$ and $|E\cap Q|\le 2\ell-6d$. We have no argument forcing such a fifth edge.

> **Lean · (11).** [`quinta`](../../selection/lean/Acople.lean#L139-L162) uses $P_7$, $S\subseteq H$, $|S|\le4$, `Grafo`, $t=\ell+1$, $3d\le\ell\le4d$, $|P|=|Q|=2d$, $|M|\le2d$, $E\in H$, $E\cap L=\varnothing$ and $|E\cap P|\le\ell-2d$. The conclusion is $2\ell-6d<|E\cap Q|$. It selects $U$ inside $P\setminus E$, with no bound needed on $|L|$. **Written.** When $k=4d$, $2\ell-6d+1=2t-3k/2-1\ge2\varepsilon k-1$. The exclusion holds throughout $H$ and thus also in any eight-edge witness. It gives no existence claim for that fifth edge.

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

> **Lean · (12).** [`intervalo`](../../selection/lean/Acople.lean#L107-L135) assumes $P_7$, $S\subseteq H$, $|S|\le4$, `Grafo`, the third request below $t$, $M\cup U\subseteq W$, $F\in H$ avoiding $W$, and (12) with natural `lo` and `hi` in place of $h,x$. It accepts an arbitrary set $E$ and proves both strict inequalities for the given $F$. It does not choose $E,W,F$.
>
> **Written.** For this application $|W|\le\ell$ gives a real $F$ by `exists_reply`. Membership $E\in H$ permits (6), and $h\ge0$ was proved above. For $D_0=M\cup U$ the smallest number of extra points needed is $\max(0,k-x+1-|D_0\cap E|)$, since $|E|=k$ and $x\ge1$. Adding $|D_0|$ gives the stated minimum. Restricting the count to points inside $A\cup B\cup C\cup D$ in the original four-edge notation would fail to bound a general reply.

### An obstruction for whole classes

Suppose every point of the four-edge union has degree two. Opposite classes have equal sizes, since adding the sizes of two edges and subtracting the sizes of the other two gives twice the difference of the corresponding opposite class sizes. Write $a,b,c$ for the sizes of $AB,AC,AD$, respectively. Then $a+b+c=k$ and $x\le\max(a,b,c)$ by the triple $A,B,C$.

**Proposition.** If $5\ell\le4k$, the geometric $L,M,P,Q$ with whole classes cannot satisfy the third budget in (8) and (12) with $|W|\le\ell$ and $h<x$, regardless of the proportions $a,b,c$.

**Proof.** Write $u=|U|$. The three necessary inequalities are

$$
2a\le\ell+u,\qquad 2c+u\le\ell,\qquad 2b+u+h\le\ell.
$$

> **Written · hypotheses for the arithmetic.** The difference $|A|+|B|-|C|-|D|=0$ gives $2(|AB|-|CD|)=0$ and the other equalities follow by permuting the edges. Thus the triple $A,B,C$ realizes overlaps $a,b,c$. The third request costs $2a-u$, $W$ contains $2c+u$ points, and the first union in (12) contains $2b+u$ points. Each count uses disjointness of degree-two classes and $U\subseteq P$.

From $h=2k-\ell-2x+1<x$ and $5\ell\le4k$ we have $3x>2k-\ell+1\ge3\ell/2+1$. Thus $x>\ell/2$. Since $h\ge0$, both $b,c\le\ell/2$, forcing $x\le a$. Adding the first two bounds gives $a+c\le\ell$, so $b\ge k-\ell$. Hence

$$
2b+u+h\ge 2(k-\ell)+(2a-\ell)+(2k-\ell-2a+1)
=4k+1-4\ell>\ell,
$$

a contradiction. $\square$

> **Lean · arithmetic only.** [`barrera`](../../selection/lean/Acople.lean#L166-L171) takes natural $a,b,c,k,\ell,x,h,u$ with $a+b+c=k$, $5\ell\le4k$, $h<x$, $2k+1\le h+\ell+2x$, $x\le\max(a,b,c)$ and the three displayed necessary inequalities. It concludes `False`. The relation defining $h$ gives the fourth hypothesis with equality. This lemma receives all incidence information as numerical assumptions.

For the specific proportions $a=2d$, $b=c=d$, $k=4d$, one even has $h\ge d$. If $x>d$, apply (6) to the realized overlap $d$. Otherwise substitute $x\le d$ in the definition of $h$. The third budget requires $u\ge4d-\ell$, so $|L\cup U|+h\ge7d-\ell>\ell$ whenever $\ell<7k/8$. The obstruction concerns this interval argument. It does not exclude other ways to coordinate replies.

> **Written · special case.** If $x\le d$ then $h\ge6d-\ell+1>d$ since $\ell<4d$. Otherwise the realized overlap $d<x$ gives $d\le h$ by (6). The contradiction uses $7d>2\ell$, a strict inequality. This argument makes no assertion at equality.

### A constant excess does not suffice for direct scaling

Use [Fon-Der-Flaass, Kostochka and Woodall, *Transversals in uniform hypergraphs with property (7,2)*, Theorem 1](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf#page=2) with parameter $3r$, $r\ge4$. For $k=12r$, take a ground set of size $21r+1$ and fix a subset $X$ of size $12r$. The cited theorem gives $P_7$ and $t=9r+1$ for the family of all $k$-sets meeting $X$ in an odd number of points. Its seven-distinct-edge assertion implies our convention by extending shorter lists of distinct edges to seven. There are already more than seven choices obtained by replacing one point of $X$ with a point outside it.

Delete edges while preserving $t$ until the family is **critical**, meaning that deleting any further edge decreases $t$. Property $P_7$ persists. Every region of $12r+1$ points still contains an edge, because its complement has size $t-1$.

* An empty-common-intersection triple with overlaps $3r,3r,6r$ would need $36r-12r=24r$ points by inclusion-exclusion.
* An overlap of exactly $4r$ does occur. For $y\notin X$, an edge $E$ in $X\cup\{y\}$ must replace some $z\in X$ by $y$, by parity. Form a region from $4r$ points of $E\cap X$, the point $z$, and $8r$ points outside $X$ distinct from $y$. It contains an edge $F$. The region has $4r+1$ points of $X$, so parity forces the one point omitted by $F$ to be outside $X$. Thus $|E\cap F|=4r$.

This refutes direct scaling under the weaker assumption $t>3k/4$. Here $t-3k/4=1$, so it gives no counterexample with a fixed positive linear excess.

> **External and written · parity.** The external input is Theorem 1 of the linked 1999 paper with parameter $3r\ge12$. Its family supplies the initial $P_7$ and $t$. All subsequent steps use finiteness, inheritance of $P_7$ and the complement request, valid after every deletion preserving $t$. The ground set can stay fixed because isolated points do not change transversal numbers. We have $24r>21r+1$, $12r-1\ge4r$ and $9r\ge8r$, so the obstruction and both point selections hold. The excess ratio is $1/(12r)$.

### The missing selection

For each $\varepsilon>0$, does there exist $k_0$ such that for every $k\ge k_0$ and every finite critical $k$-uniform $H$ with $P_7$ and $t\ge(3/4+\varepsilon)k$, one can choose four distinct edges $A,B,C,D$ with $A\cap B\cap C=A\cap B\cap D=\varnothing$, a cover (7) of those edges, and $U\subseteq P$ with all three costs in (8) at most $\ell$, such that **for every** reply $E$ to $L\cup U$ **there exists** $W(E)\supseteq M\cup U$ of size at most $\ell$ satisfying (12)?

Even one provably available favorable $E$ would suffice. What is missing is the selection of a cover and an affordable request producing such an $E$. The proposition rules out the stated route using whole classes at degree two in its range. It leaves open partial classes satisfying the full condition (7) and other incidence patterns.

> **Open · quantifiers.** For each eligible $H$, choose the quadruple, cover and $U$ first. The proposed assertion then requires $\forall E\,\exists W(E)\,\forall F$ with the stated reply conditions. The first and last replies exist for affordable requests. In fact a single real $E$ and affordable $W(E)$ satisfying (12) would already contradict (6) via `intervalo`. No declaration produces that selection. Criticality is part of the proposed search domain and is absent from the conditional coupling implications.

## Appendix. Why the minimum is eight or nine at fixed positive excess

We give the uniform case of the [nine-edge reduction in *Degree bounded selections*](https://erdosproblems.ai/wiki/research/erdos_644/degree_bounded_selections#a-nine-edge-witness-at-the-three-quarter-threshold). For related exchanges see [*Six row exchanges*](https://erdosproblems.ai/wiki/research/erdos_644/six_row_exchanges).

Put $T=\lceil3k/4\rceil$, $v=\lfloor5k/8\rfloor$ and assume $t>T+1$. There is a triple with empty common intersection and pairwise overlaps at most $v$. Indeed, if every pair overlaps in more than $v$ points, any $k-v$ points of one edge hit all edges. Otherwise choose two edges whose intersection has size $s\le v$. Forbid that intersection and $\max(0,k-s-v)$ further points in each difference. The cost is at most $\max(v,2(k-v))\le T+1$, since $2\lceil3k/8\rceil\le\lceil3k/4\rceil+1$. A reply completes the triple.

> **Written · appendix.** The appendix supplies the entire nine-edge argument outside Lean. In the first branch, removing $k-v$ points of the chosen edge leaves only $v$, fewer than any pairwise intersection. Thus $t\le k-v\le T+1$, impossible. In the other branch the request costs $\max(s,2(k-v)-s)$ and the reply meets each old edge in at most $v<k$. The old intersection was forbidden, so no singleton covers the triple.

Index the edges by $1,2,3$. Write $B_i$ for the intersection of the other two edges and $C_i$ for the points private to edge $i$. Let $p_i=|B_i|$, $q_i=|C_i|$, $s=\sum_i p_i$ and $d_i=p_i+q_i$. Reindex so $p_1\ge p_2\ge p_3$. Then $q_i=k-s+p_i$. The pairs hitting the triple join different $B_i$ classes or join $B_i$ to $C_i$.

We cover every such pair by at most six sets, each of size at most $T+1$. First use at most two auxiliary sets of size at most $T$. Whenever one contains points of $C_i$, include all of $B_i$ in that set. Let $R_i$ be the remaining part of $C_i$ and $N=s+\sum_i|R_i|$. The following choices give $N\le2T$.

1. If $p_1\le k/2$ and $d_2\le T$, take $B_2\cup C_2$ and $B_3\cup C_3$. Both fit since $d_3\le d_2$. Then $N=k+p_1\le2T$.
2. If $p_1\le k/2$ and $d_2>T$, start with $B_2$ and $B_1\cup B_3$. The latter has size $k+p_2-d_2\le3k/2-T\le T$. Fill both to $T$ from the corresponding private classes, possible since $d_2>T$ and $d_1+d_3=2k-2p_2\ge k$. This removes $2T-s$ private points from a union of size $3k-s$, leaving $N=3k-2T\le2T$.
3. If $p_1>k/2$ and $p_2+p_3\le3k/4$, start with $B_1$ and $B_2\cup B_3$. Both fit. Since $d_1=k+p_1-p_2-p_3>3k/4$ and $d_2+d_3=2k-2p_1\ge3k/4$ by $p_1\le v$, each can again be filled to $T$. Thus $N=3k-2T$.
4. Otherwise take $B_1$ and as many points of $C_1$ as fit in a single set of size $T$. If all fit then $N=2k-p_1\le2T$. If some remain then $N=3k-p_2-p_3-T\le2T$.

> **Written · four cases.** Each edge consists of $C_i$ and the two $B$ classes indexed by the other positions, so $d_i=k-s+2p_i$. Consequently $d_j+d_h=2k-2p_i$ for distinct $i,j,h$. In case 1 the remaining count is $s+q_1$. In cases 2 and 3 the two starting sets partition all $B$ classes. Fill each from the $C$ classes of its own indices. Their total available sizes, including the starting points, are the corresponding sums of $d_i$. An integer at least $3k/4$ is at least $T$, so every fill is possible. Only private points are removed from the later count, giving $3k-s-(2T-s)$. In case 4 subtract $\min(q_1,T-p_1)$ from $3k-s$. If $C_1$ does not fit, $p_2+p_3>3k/4$ gives $3k-p_2-p_3-T\le2T$.

Finally group the remaining points into $B_i\cup R_{i-1}$ cyclically. Every uncovered candidate pair crosses groups. Assign a different perfect matching of $K_4$ to each group. Split that group into two balanced parts and label each part by one of the two edges of its matching. At each vertex of $K_4$ collect all parts whose labels contain it. Edges from distinct perfect matchings always intersect, so these four sets cover every remaining pair. Each set has size at most $\lceil N/2\rceil+1\le T+1$, since rounding up three halves costs at most one beyond rounding up their sum.

Replies to these at most six sets, together with the original triple, form a witness. Any transversal of at most two points would be a candidate pair and would miss the reply to a set containing it. Coincident replies only reduce the size. Thus $m\le9$, as asserted. $\square$

> **Written · final cover.** A remaining $B_i,C_i$ pair lies in groups $i$ and $i+1$ cyclically. Two different $B$ classes also cross groups. The three matchings are $12/34$, $13/24$, $14/23$. Disjoint edges of $K_4$ belong to the same matching, so different labels from different matchings share a vertex. If $o$ group sizes are odd, a vertex collects at most $(N+o)/2$ points. Since $o\le3$ and $o\equiv N\pmod 2$, this is at most $\lceil N/2\rceil+1$. All requests cost at most $T+1<t$, hence real replies exist. The appendix proves the unrestricted bound $m\le9$ and does not preserve a prescribed selection.

## Formal scope

* [Intercambio.lean](../../selection/lean/Intercambio.lean) proves the exchange identities and balance, constructs the global minimum and proves the simultaneous conclusion (1) in `Erdos644.IntercambioPrivadas.testigo`. This construction uses $P_7$ and $t>2$ and needs no uniformity or upper bound on $m$.
* [Acople.lean](../../selection/lean/Acople.lean) takes (7) as `Grafo`. The results `supervivientes`, `cruce`, `coste`, `ocho` and `exclusion` establish the necessary form (9), the forced intersection in $Q$, (10) and the $P_8$ consequences. The theorem `quinta` chooses $U$ after $E$ for (11). The theorem `intervalo` proves the interval inequalities for an arbitrary set $E$ and a given real reply $F$ avoiding $W$. The theorem `barrera` proves the arithmetic contradiction under the displayed numerical hypotheses.
* The union bound, (4)–(6), the geometric verification of (7), the reverse inclusion for (9), the selection and budget calculations outside those Lean statements, the parity example and the appendix are written arguments. The Lean files do not establish the missing selection or settle the asymptotic question.
