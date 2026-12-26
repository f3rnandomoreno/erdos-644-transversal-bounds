# Reading the 157/187 proof through Lemma 11

This map covers §§1–7 of [Fernando Moreno Ruiz, *A bound of 157/187 for property (7,2)*](../../refined.pdf) at commit `114c7c3415476bfe00dfa7b6755e1f1cde2ed68e`. Line numbers refer to [refined.tex](../../refined.tex). The SHA-256 of that source is `e5eabaa290186849d7895a283a052b8f91e677305993f59e85026a6f7030d357`.

A good triple has empty common intersection. Sizes are divided by $N=k/187$. The assumed counterexample has $P_7$ and $\tau>\lceil157N\rceil+1$.

* [incidences.py, lines 17–79](../../incidences.py#L17-L79) checks all allowed pairs of membership masks against **every** split option, given the stated avoidances. It checks the number and kinds of splits.
* [arithmetic.py, lines 46–68](../../arithmetic.py#L46-L68) checks satisfiability of each implication's premises and refutes the negated conclusion. The [driver](../../arithmetic.py#L726-L737) shows which results it carries forward.
* [certificates.py, lines 70–109](../../certificates.py#L70-L109) independently verifies nonnegative rational row combinations. Each strict inequality has a common positive slack $Z$ after homogenization. The combination would force $Z\le0$. Cases may have inconsistent premises. The 421 certificates end at Corollary 10.

**Written steps.** The paper supplies the edges, the minimizations, the translation from actual sets to scalar hypotheses and the use of $P_7$. These scripts check parts of the argument under those hypotheses. They do not constitute a formal verification.

## Proof map

The last column gives the exact output labels and counts from `certificates.py`. A dash means no separate rational certificate group.

| Paper | Step and checks | Certificates |
|---|---|---|
| [§1, 93–121](../../refined.tex#L93-L121) | Finite reduction by induction, seven distinct edges convention and block contradiction are written. A query has fewer than $157N+2$ points, hence at most $\lceil157N\rceil+1$. Choose a real edge avoiding each block. Every pair meeting the anchors misses one such edge. | — |
| [123–154](../../refined.tex#L123-L154) | [`rounding()`](../../arithmetic.py#L659-L711) checks subset errors, integer budgets and region capacities. [`capacities()`](../../arithmetic.py#L104-L113) sends restricted amounts to unshared blocks first. Identical pairs can be pooled. | — |
| [Lemma 2, 157–186](../../refined.tex#L157-L186) | [`three_anchors()`](../../incidences.py#L86-L106) checks cyclic and star masks. [`initial()`](../../arithmetic.py#L135-L164) checks both load formulas, the star allocation and all three large-contact consequences. | — |
| [188–239](../../refined.tex#L188-L239) | [`four_anchors()`](../../incidences.py#L109-L146) covers the four products, rows I–III, separate products and one overflow. [`capacities()`](../../arithmetic.py#L114-L132) checks their load identities and overflow split. | — |
| [§2, Lemma 3, 243–300](../../refined.tex#L243-L300) | [`initial()`](../../arithmetic.py#L166-L205) checks the small products, ordered query, row I, joint excess and fallback. Keep $q\ge r$ until the first loads fit. [Both fallback orders](../../incidences.py#L147-L159) are [run](../../incidences.py#L251-L256). | [`Three products` 9, `Middle intersection` 10, `Asymmetric excess` 12](../../certificates.py#L112-L129) |
| [Lemma 4, 301–368](../../refined.tex#L301-L368) | [`minima()`](../../arithmetic.py#L218-L256) checks unrestricted descent, the smaller-pair cut and both large-maximum branches. Use separate products or [`Large maximum, empty opposite trace`](../../incidences.py#L160-L165). | [`Unrestricted minimum` 14](../../certificates.py#L130-L138), assuming the first descent bound |
| [370–390](../../refined.tex#L370-L390) | [`minima()`](../../arithmetic.py#L257-L279) and [`improvement()`](../../arithmetic.py#L208-L215) check the restricted order, gap cut, descent at equality and third contact. See below. | — |
| [§3, 393–456](../../refined.tex#L393-L456) | [`replies()`](../../arithmetic.py#L282-L318) checks the signed first cut, `G minimum`, Lemma 5 via rows II and III, then `I minimum` in reverse. The two prescribed sets need no nesting. | [`Positivity of g` 6](../../certificates.py#L139-L144) |
| [458–511](../../refined.tex#L458-L511) | [`coordinates()`](../../arithmetic.py#L371-L404) converts both replies, checks the second cut and `F minimum`. The cut includes both actual traces of $G$ on $BE,CE$, giving disjoint traces for $F$. [Integer selection](../../arithmetic.py#L709-L711) gives $q<x$. | — |
| [§4, Lemma 6 and Corollary 7, 513–613](../../refined.tex#L513-L613) | [`response()`, R1–R3](../../incidences.py#L171-L199) checks the three covers. [`coordinates()`](../../arithmetic.py#L405-L444) checks loads, two forced inequalities, the disjunction and all three cases giving $o\ge51$, $X<7$. | [`F loads` 14, `Bounds for X and o` 8](../../certificates.py#L168-L180) |
| [Lemma 8, 615–667](../../refined.tex#L615-L667) | [`orientation()`](../../arithmetic.py#L321-L351) checks both directions. Exactly one new contact is large. Apply row III to the original triple or II to the triple containing the first reply. | [`Orientation` 12](../../certificates.py#L147-L155) |
| [§5, 668–735](../../refined.tex#L668-L735) | [`charge()` and `pivot()`](../../incidences.py#L202-L230) check products. [`pivot()`](../../arithmetic.py#L447-L462) checks both splits. [`cross()`](../../arithmetic.py#L487-L496) checks charge loads and a weakened non-strict bound. | — |
| [736–810](../../refined.tex#L736-L810) | [`cross()`](../../arithmetic.py#L465-L516) checks the three queries, exterior remainder, failed pivot and four alternatives. The actual row identities are given below. | [`Cross queries` 128](../../certificates.py#L181-L190) |
| [§6, 811–912](../../refined.tex#L811-L912) | [`concentration()`](../../arithmetic.py#L519-L574) checks the first-reply branches and F1, F2, F3 separately. The certificates use the original four alternatives directly, bypassing $T,T'$. | [`G1, I1, F4` 24, `G4 or I4` 120](../../certificates.py#L191-L201) |
| [Corollary 10, 915–924](../../refined.tex#L915-L924) | [`concentration()`](../../arithmetic.py#L575-L585) combines all rows. The strict $y>68$ puts the **closed** upper endpoint 68 inside Lemma 4's open gap. | [`Gap` 64](../../certificates.py#L202-L203) |
| [§7, Lemma 11, 925–973](../../refined.tex#L925-L973) | [`compact(base, reverse)`](../../arithmetic.py#L588-L622) checks either selected orientation, including ties. It takes three strict failures from the written proof. | — |

## Three points where the choice of edges matters

**Restricted minimum.** Query $\lceil157N\rceil$ points of one edge, then query its intersection with the reply, of size at most 30. This gives a good triple. Minimize $(x,y,z)$ globally to prove the class $x\le254/3$ nonempty. In the smaller-pair cut at lines 325–331, if the intersection alone exceeds $k-xN+1$ points, querying it leaves fewer than $xN$ points in each edge. Then choose afresh, minimizing $(y,x,z)$ **within that class**. For any pair of size $60<s\le y$, the symmetric cut gives two new contacts at most $(217-s)/2<78.5$. If both exceed $s$, Lemma 3 makes both large and Lemma 2 rules out three large contacts. The two would sum to more than $97+s>217-s$. Thus the new middle is at most $s$. For $s<y$ this contradicts selection. For $s=y$ and $2x+y>217$ both new contacts are below $x$, improving the maximum or, if $x=y$, the middle.

**One reply per row.** Fix $G,I,F$ first. Each query covers the union of the two actual traces on $CE$ and cuts the target's exterior up to its allowance. Use that row's single reply $W$ for both covers. Apply $P_7$ separately to each anchor list with its blocks. Different rows may receive different replies.

| Row | `cross()` target | [Charge and pivot masks](../../incidences.py#L257-L259) | `compact()` orientation | Strict upper bound on excess |
|---|---|---|---|---|
| $(G,I)$ | I | BCEGW, BEIW | G, `False` | $S-R-T'$ |
| $(I,G)$ | G | BECIW, BCGW | I, `True` | $R-S-T$ |
| $(I,F)$ | F | BECIW, BCFW | unused | — |

**Keep both witnesses.** For $(G,I)$, excluding I1 and I4 makes pivot tests 1, 2 and 4 fit since $m+\delta\le63.5$ and $v\le83$. Hence $127<n+\delta+\nu\le y+S+v$. For this very $W$, Lemma 2 gives $\epsilon>0$ and strict charge gives $\epsilon<b_G-v<S-R-T'$. Reverse the roles for $(I,G)$. Both bounds now hold for their respective witnesses. Choose the smaller **upper bound**, at most their average $X+Y-7-2w\le11/3$. The code assumes this comparison at line 605 and the three strict consequences at line 618. The [negative control](../../arithmetic.py#L583-L584) tests why always taking the first endpoint would be insufficient in the scalar system.

## Supplementary check of both witnesses

[`joint.py`](joint.py) is new to this guide. It uses separate trace variables for the two replies and the same offsets and reserves across rows. It assumes the strict cyclic and charge inequalities, failure of at least one actual pivot test, trace bounds and the exclusions of alternatives 1 and 4. It deduces the third pivot failure and the excess estimate in each row **before** selection, then checks both strict orders and the tie jointly. Removing $\nu\le v$ in either row lets a scalar counterexample through. Such a counterexample need not be a hypergraph.

## Replay from the repository root

```sh
python3 -I -B incidences.py
python3 -I -B certificates.py
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -I -B arithmetic.py
.venv/bin/python -I -B review-2026-12-26/refined/joint.py
```

The original programs in a clean archive and the separate supplement each exited with code 0 using Python 3.14.7 and z3-solver 5.5.0.0. Expect 26 covers, 189 pairs, 303 assignments and six detected mutations, 421 certificates and two feasibility controls, and 163 implications with seven negative controls. The arithmetic total includes §§8–9. The supplement adds five implications and two negative controls. Leave assertions enabled.
