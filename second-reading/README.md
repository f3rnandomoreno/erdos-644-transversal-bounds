# Further checks for Erdős problem 644

Fernando Moreno Ruiz · 26 December 2026

These supplements concern existing submissions. The written arguments and the Lean statements have different scopes. OpenAI Codex and its agents prepared this material and checked the correspondence. Those internal checks do not constitute an external review.

## ed5x86 · The even-rank equality examples

[Proposition 16(c), p. 14](../cosets/cosets.pdf#page=14) of version 5.2 now proves the required parity claim without importing criterion (15). The [changes from 5.1](../cosets/README.md) leave Theorem 1 and its hypotheses intact. The proof uses [Lemma 2, pp. 2–3](../fano/fano.pdf#page=2) of *Prescribed edges at the Fano threshold*. The paragraph on sets meeting all lines now explains the binary labelling and the disjoint line.

1. Repeat entries of a nonempty bad subfamily to obtain seven positions. The inequality $17n<30k$ gives $6n<11k$. Lemma 2 supplies a **single plane** on those positions. Relabel its positions as in the lemma, starting at zero in [Parity.lean](Parity.lean). Each point is absent on some entire line. This is the written input to `p7_of_classification`.
2. Each row has odd intersection with both colours. On each line the XOR therefore has a point of each colour. See `region_odd` and `two_points`. This remains true with repetitions.
3. At a fixed vertex let $r_L$ count incidences on line $L$. It is zero on one line and at most two on each other line. Hence $\sum_L(r_L+(r_L\bmod 2))\le12$. Each incidence counts three times. Summing over vertices gives $14+21k\le12n$ by `point_bound`, `total_bound` and `no_fano_pattern`. But $4n\le7k+4$ gives $12n\le21k+12$.

For the other direction of Theorem 1 the [written inputs to the load proof](../review-2026-12-26/cosets/README.md) still apply unchanged. Check Lemma 6, the placement and repair in Proposition 7, Lemma 4 and Proposition 12 against `upper_from_placement`. Propositions 13 and 17 are separate results.

## rf42vf · From Lemma 11 to the final contradiction

The [paper](../refined.pdf) and [source](../refined.tex) are unchanged from 019c676. Start with the [map through §7](../review-2026-12-26/refined/README.md). [Finish.lean](Finish.lean) checks integer statements used in [§8](../refined.tex#L975-L1052) and [§9](../refined.tex#L1053-L1128). It imports only Std.

**§8.** In `Cuts` the first four equalities record the three ranks and union size. The remaining seven inequalities are the lemma's cuts. For a direct integral assignment put $l=K-2M$, use the paper's initial balances $b_i$, and set

$$
x=l-b_1-q_2,\qquad y=l-b_2-q_3,\qquad z=l-b_3-q_1.
$$

Send $r_1=\max(0,y,y+x)$ units from 1 to 2, $r_2=\max(0,z,z+y)$ from 2 to 3, and $r_3=\max(0,x,x+z)$ from 3 to 1. Send each remainder to the other available colour. The theorem `distribute` proves that these three numbers are within supply and give all three balances at least $l$. The theorem `split_private` realizes a requested contribution $r-a$ by taking $(r-a)_+$ outside the reply and $(a-r)_+$ inside it, with the other colour receiving the rest.

The hypothesis $K\ge2M-1$ gives $l\ge-1$ for `marks`. Each extra mark lowers the corresponding balance by two. With $z$ now the total marks, their final balances sum to $K-2z$, so `loads` bounds all three loads. The written incidence step is essential. Every pair meeting the triple joins different colours, since it joins distinct doubles or one double and its opposite private region. To meet the reply the pair must include a mark. Two marks share a block and a single mark shares the other endpoint's block.

**§9.** The conclusion of `adaptive` chooses three integer amounts **before** quantifying over the traces. Use the actual triple selected in Lemma 11. In the following table $N=k/187$ and the paper uses normalized sizes until its final rounding step.

| Lean input | From the paper |
|---|---|
| $k,K,x,b,d$ | Actual point counts for rank, union, BE, BW, EW. In particular $x=N x_0$ in this section. |
| $X,Y,w$ | Multiply the original offsets by $4k$. These are integers because each normalized count multiplied by $4k$ is 748 times its point count. Thus $2X+Y\le64k$. |
| `row`, `small`, `data`, `priv` | Either selected orientation, $748K-1256k=4k\epsilon$, Lemma 11's bounds and nonnegative private sizes. |
| $m,u,v,t$ inside the proof | $4k$ times $m_*,u_*,v_*,v_*'$ respectively. Here the local variable $t$ is the BW allowance. |
| $i,j,l$ | Round BE up and EW, BW down to whole points. The integer query costs at most $M=\lceil157k/187\rceil+1$. |

Query the other points in the union except the private regions of B and E. Since $\tau>M$, there is one actual reply H. Its three traces are $h,g,f$ on BE, EW, BW. Its W-private trace is zero. Hence $|H\cap W|=g+f$ in point counts and Corollary 10 gives precisely the disjunction in `adaptive`. The bound $m<272k$ rules out the large branch. The proof uses the **rounded** BE bound $748h<u+748$ throughout `finish`, so no equality with an unrounded trace is required.

Apply `distribute` in order W, B, E with doubles $(x,d,b)$ and private traces $(0,a_B,a_E)$. If $K<2M-1$, the binary construction in Lemma 2 has $2\,\mathrm{load}\le K+3$ in each of four blocks. Then `half_split` gives a contradiction via the three original anchors. Otherwise §8 supplies three blocks for W, B, E, H. Choose one disjoint edge per block as in §1. Every pair hitting the anchors lies inside a block, so it misses that block's edge. This contradicts $P_7$ even if some edges coincide.

The selection of the witness in §§1–7, the incidence interpretation, the disjoint edges and the final invocation of $P_7$ remain written arguments. The script [colours.py](../checks/colours.py) independently realizes assignments and tests actual pairs for small ranks.

## g4bmp7 · Fixed texts for an independent reading

The two original notes and their 54 Lean queries are unchanged. Read [selection §§5–6](../selection/selection.md#L163-L199) before the [expanded §§7–8](../review-2026-12-26/selection/selection.md). Preserve the selected family and the original avoided set in the minimum over extensions. In the [exchange note](../selection/exchanges.md) the minimum is instead over all bad witnesses. For the written steps see the annotated [union estimate and tests (4)–(5)](../review-2026-12-26/selection/exchanges.md#L72-L106), [coupling, (6) and cover (7)](../review-2026-12-26/selection/exchanges.md#L107-L211), [parity example and appendix](../review-2026-12-26/selection/exchanges.md#L269-L314). These results leave the general selection problem open.

## Earlier entries

The [22 December guide](../review-2026-12-22/CHECKPOINTS.md) and [four checks](../review-2026-12-22/README.md) cover dyag9m, pevrcm and 5e55xt. The same seven cuts occur in [the earlier three-colour lemma](../seven.tex#L917-L937). The theorem `earlier_bound` also verifies the integer implication from the 157/187 estimate to the 21/25 estimate. This implication is conditional and does not check the original proof or its eight-edge companion.

## Replay

From the repository root with Python 3.10 or later, elan, Lean 4.36.0, Mathlib and shasum installed, run

~~~sh
(cd cores-lean && lake exe cache get)
sh second-reading/replay.sh
~~~

An existing project can be selected with an absolute LEAN_PROJECT path if its manifest and toolchain match. The script compares the outputs with [10](finish.txt) and [11](parity.txt) axiom reports, then runs the Fano and three-colour tests. Only standard axioms occur. For the earlier checks see [the first replay instructions](../review-2026-12-26/README.md) and [the December 22 instructions](../review-2026-12-22/README.md).
