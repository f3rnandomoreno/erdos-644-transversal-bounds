# A Lean check of the pencil-and-line load bounds

[Paper](../../cosets/cosets.pdf) · [Source](../../cosets/cosets.tex) · [Lean 4.36.0](Loads.lean) · [Audit output](checked.txt)

This supplement concerns [ed5x86](https://erdosproblemaday.com/submission/ed5x86), [version 5](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/8fe246f3ae9f563ec87a366e42da72de3b3115da/cosets/cosets.tex). The SHA-256 of that TeX source is `bb299b6ad4f32a55e80ccf5c5df19b5ca6d84957efd51cf4cfc8915d7de676a6`. Theorem 1 concerns the complete binary sum layer, with $k\ge70$, $\rho\le k/13$, and three disjoint difference bases outside a minimum parity-compatible representative (condition B). In Lean, r denotes $\rho$, d denotes $d'(s)$, t denotes $\tau$, and the target is $\lfloor(3k+5)/4\rfloor=\lceil(3k+2)/4\rceil$.

**Clarification in version 5.1.** With constant labels the coset family can be empty. The statements about (B) and the value of the minimum representative in the opening of Section 7 concern only the nonempty case. Theorem 1 already requires this. The numerical claims are unchanged.

## Where to start

1. **Upper load.** [load_bound](Loads.lean#L49-L86) gives all nine integral class sizes and all three free-line inequalities from (S0)–(S3), $0\le d\le\rho+1$, $\rho\ge0$ and $k\equiv d\bmod 2$. Its conclusion is an existence statement. The only numerical inputs are the displayed hypotheses. In particular no class sizes or free-load inequalities are assumed.
2. **Actual rows.** [free_counts and certificate_bound](Loads.lean#L204-L239) pass from populations of the six noncentral labels and four actual edges to a transversal. [common and fano](Loads.lean#L134-L202) check the incidence table and the seven-edge argument. Use the vertex type as the ground set and enumerate all vertices once in U. H is the predicate of being an edge. A seven-entry list is indexed by the seven lines. Repeated entries are allowed. The minimum hitting-set hypothesis in the last theorem is used only for the size of an actual transversal.
3. **Lower load.** [point_lower, total_lower and lower_bound](Loads.lean#L241-L286) check every admissible incidence pattern, add the point inequalities, and round. The list consists of one mark per vertex, recording its label and membership in the four rows. With $m_1$ single occurrences among A, B, C and $\nu$ vertices in none of the four rows, the result is
   $$4k+m_1+\nu\le n+\ell(F_a)+\ell(F_b)+\ell(F_c).$$
   For the lower ceiling, the hypothesis $d\le m_1$ is justified below.
4. **Combination.** [upper_from_placement](Loads.lean#L287-L325) combines these checks with the size reduction. It proves the two upper bounds under explicit structural inputs. The Lean file does not derive the structural inputs from binary linear algebra or formalize the equality examples in full.

## Checking the construction in Section 4

Use the notation of [the size calculation](../../cosets/cosets.tex#L392-L469). In the Lean witness $u=\kappa$, $v=\zeta$, $h=r_0$, $(x,y,z)=(x_2,y_2,z_2)$ and $(b,c)=(t_b,t_c)$. In particular $h+x+y+z=k$. The signed integer ceilings for $x,y$ are intentional. The intermediate numerators may be $-1$. [split_parity](Loads.lean#L25-L45) splits $d$ so the extra cost of rounding these two halves is at most $\varepsilon(d)$, including $d=0$. The three loads are

| Free line | Label populations | Slot expression |
|---|---|---|
| $F_a$ | $a,b',c'$ | $v-z+y+x$ |
| $F_b$ | $a',b,c'$ | $z+u-y+b+x$ |
| $F_c$ | $a',b',c$ | $z+y+u-x+c$ |

Each expression is at most $Q=\lceil(4k-n+d+\varepsilon(d))/3\rceil$. For the reverse estimate in Section 2, the points in exactly one of A, B, C form their symmetric difference, since no label is admissible in all three. This set has cardinality congruent to $3k$ modulo two and label sum $3s=s$. Hence its size is at least d.

### Why the placement hypothesis holds

[Placement and repair](../../cosets/cosets.tex#L470-L520) only require the slot equations and lower bounds listed in Placement. Divide the minimum representative into parts of sizes b and c. In its complement reserve the first endpoints of bases 1, 2, 3 in $Y_1,X_1,Z_2$ respectively and all second endpoints in $Z_1$. These four slots have capacities at least $\rho,\rho,\rho,3\rho$. All reserved points are distinct. Fill the remaining slots arbitrarily since their residual capacities sum to the number of unplaced vertices.

The three double classes $X,Y,Z$ lie in AB, AC, BC respectively. Their second parts and the unused class R make D. The two parts of the minimum representative lie only in A. This gives the four required sizes and the six noncentral populations in Realized. For each row E its error $g(E)+s$ belongs to the difference space by parity. The errors of A, B, C sum to zero. A swap relabels the points into each other's slots, preserving all populations.

| Basis | Swapped slots | Changed rows | Error to cancel |
|---|---|---|---|
| 1 | $Y_1,Z_1$ | A, B | B |
| 2 | $X_1,Z_1$ | A, C | A **after** the first swaps |
| 3 | $Z_2,Z_1$ | D only | D |

Each indicated error is a sum of basis differences. The unused bases stay in their slots. After the second operation C has zero error by the invariant. Full membership in the prescribed-sum layer now gives four actual edges.

## The other inputs to the all-size argument

* [Short representatives](../../cosets/cosets.tex#L350-L382). With one reference column, express $s+k g(x_0)$ in a basis of differences from it. Toggle the reference point if necessary to match parity, giving $d\le\rho+1$. If $q<t$, $\rho\le q$ and $w=n-q\ge\rho+1$, choose a w-set containing one specified endpoint from every basis pair and a point outside the basis. Avoid all opposite endpoints. There are $n-2\rho\ge w-\rho$ outside points. Swapping the chosen endpoints realizes syndrome $w g(x_0)$ for the outside point $x_0$. The complement of this w-set has size q and cannot be a transversal. Hence an edge lies inside the w-set. Remove that edge and toggle $x_0$ when w is odd. This gives $d\le n-q-k+1$. The formal step closes then gives $Q\le q$ for $4q\ge3k+2$.
* [Large ground sets](../../cosets/cosets.tex#L653-L693). For $n=7a+j$ put a vertices in each class and distribute the j extras on distinct labels. For $j=3,4$ take a subset of a four-point complement of a line. Maximum extra line costs for $j=0,\ldots,6$ are $0,1,2,2,2,3,3$. When $a\ge2\rho$ put one whole basis in each of three noncollinear classes. Every line complement contains a whole basis. If the class bound is at most $n-k-\rho$, the complement has room for a k-set containing the first endpoints and excluding the second endpoints, since $k\ge\rho$. Swap to the prescribed sum. This yields an edge in each of the seven complements, impossible by the common-line argument. This is the test argument of ground_bound.
* The remaining inputs are elementary. Any $n-k+1$ vertices hit every k-set. The formal [reduction](Loads.lean#L88-L132) uses the dense test to force $4n\le7(k+\rho)+1$. Under the contrary assumption $t>\lceil(3k+2)/4\rceil$, the trivial bound also forces $4n\ge7k$. The resulting interval implies the room conditions by clean.

## A short independent check of attainment

For the examples in Theorem 1 one can bypass the coding criterion in the paper. Use [Lemma 2 of the Fano note](../../fano/fano.pdf), with $6n\le11k$. If a bad list existed, assign each vertex a line on which it is omitted. At position i let $\alpha_i$ count omissions beyond those assigned. Then $\sum_i\alpha_i=4n-7k$. On **any** line L of three positions, the assigned pattern alone includes each vertex either zero or twice, since its assigned line meets L in one or three positions. Thus the symmetric difference of the three actual rows has size at most $\sum_{i\in L}\alpha_i$.

For odd k take all k-sets on $n=k+\lceil(3k+2)/4\rceil-1$ vertices. Every triple symmetric difference has odd size, hence size at least one. For even k take the odd-intersection family in [Section 7](../../cosets/cosets.tex#L923-L969) on $n=k+\lceil(3k+2)/4\rceil$ vertices. Every triple symmetric difference has even size and meets the distinguished color oddly, hence has size at least two. Summing the seven line inequalities would give $7b\le3(4n-7k)$ for $b=1,2$ respectively. The last two Lean declarations check this sum and its numerical impossibility for $k\ge70$, including the applicability of the Fano threshold.

The complete layer has transversal number $n-k+1$. In the even case both color classes have sizes from 4 to k. Four disjoint cross-color pairs give the representative and three bases. A k-set with even intersection exists because the feasible counts are consecutive from $k-|U\setminus X|$ to $|X|$, spanning at least two integers. Its complement hits the family. Every $(k+1)$-set contains both colors and can lose a point of the appropriate color to obtain an edge. Thus the transversal number is $n-k$.

## Reproduction

From this directory use elan with Lean 4.36.0. Only Std is imported.

~~~sh
lean +leanprover/lean4:v4.36.0 Loads.lean > replay.txt
diff -u checked.txt replay.txt
(cd ../../cosets && shasum -a 256 -c SHA256SUMS)
python3 -I -B ../../cosets/teorema_l_checks_v4.py --full
~~~

The 18 axiom queries report only standard axioms or none. The finite Python sweep returned 17,652,116 checks with zero failures. The sweep does not replace the structural arguments. This is an AI-assisted supplement prepared by OpenAI Codex for Fernando Moreno Ruiz, with no claim of external verification.
