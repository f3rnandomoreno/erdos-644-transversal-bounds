# From one compact triple to the integer bound

Fernando Moreno Ruiz · 26 December 2026 · Supplement to [rf42vf](https://erdosproblemaday.com/submission/rf42vf)

[LastStep.lean](LastStep.lean) checks the finite-family argument in [§§8–9](../refined.tex#L975-L1128) of [the 157/187 paper](../refined.pdf). The manuscript at [593579d](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/593579d5b907cf559f32422a8826c3519f7aac99/refined.tex) is unchanged. The new proof connects the [earlier arithmetic](../second-reading/Finish.lean) to actual sets, replies and the local transversal property.

## What Lean proves

Read [bound_of_row](LastStep.lean#L763-L797) together with the [two inputs](LastStep.lean#L384-L393). Let $H$ be a finite $k$-uniform family, $k>0$, with $P_7$. Suppose three members $W,B,E$ satisfy the compact-row conditions and the pair gap at $W$. Then

$$
\tau(H)\le \lfloor(157k+186)/187\rfloor + 1 = \lceil157k/187\rceil + 1 .
$$

The theorem uses no premise about the value of $\tau$. The proof assumes failure of the bound internally to obtain the disjoint replies. The two inputs come from the earlier **written** argument under that same counterexample assumption.

* **GapAt.** For every $R\in H$, $187|W\cap R|\le60k$ or $187|W\cap R|>68k$. This is the restriction of [Corollary 10](../refined.tex#L915-L924) to the chosen $W$.
* **CompactRow.** Use the [coordinates](../refined.tex#L459-L469) and the [selected row of Lemma 11](../refined.tex#L925-L974). Here all set sizes are point counts. If $a,c,z$ count the original doubles corresponding to the paper's $x,y,z$, the three integer offsets in Lean are $X=748a-268k$, $Y=748c-268k$ and $w=748(a+c-z)-388k$. This multiplies the normalized offsets by $4k$. With $K=|W\cup B\cup E|$, the scaled excess is $748K-1256k$. Either orientation is allowed. The empty triple intersection and uniformity give the remaining private-size constraints.

The extraction of this triple and gap in §§1–7, the reduction from infinite families and the convention testing only seven distinct edges remain outside this formalization. This file alone does not establish the unconditional bound or the conjectured asymptotic coefficient.

## How to read the proof

1. [obtain_cuts](LastStep.lean#L425-L472) fixes the three vetoed subsets and the entire W-private region. One application of the transversal number produces one edge R avoiding their union. All traces come from this same edge. In particular its contact with W is exactly the sum of its EW and BW traces.
2. [colors](LastStep.lean#L595-L634) constructs subsets of the private regions and proves that every pair hitting W, B and E has its endpoints in different colours. The integer assignment and the set construction are linked by the actual sizes and balances.
3. For small union size, [half_cover](LastStep.lean#L729-L753) covers these pairs with four blocks. Otherwise [mark_cover](LastStep.lean#L683-L707) covers the pairs also hitting R with three blocks. Each block contains both endpoints of every pair it covers.
4. In either branch [bound_of_row](LastStep.lean#L763-L797) takes a real edge of H disjoint from each block. The lemma [seven_hits](LastStep.lean#L306-L330) uses the image of the seven positions, allowing repeated edges and singleton transversals. A pair hitting all seven must be contained in a block and therefore misses the corresponding edge.

[instance44](LastStep.lean#L799-L862) checks that the assumptions can hold together. Its three 44-sets have doubles of sizes 17, 22 and 19 and private regions of sizes 3, 8 and 5. Their union has 74 points. The pair {0, 17} already hits all three. This example tests the interface only.

## Replay

The single file embeds the [common definitions](../selection/lean/Erdos644/Defs.lean) and the previous integer lemmas. New material starts at [line 290](LastStep.lean#L290). Use Lean 4.36.0 and the Mathlib revision in [the pinned manifest](../cores-lean/lake-manifest.json). From the repository root run

~~~sh
(cd cores-lean && lake exe cache get)
sh last-step/replay.sh
~~~

If a matching project is already populated, set LEAN_PROJECT to its absolute path and omit the cache step. The script compares the complete compiler output to [13 axiom reports](checked.txt). The proof of the bound uses only propext, Classical.choice and Quot.sound. In separate negative controls Lean rejected changing the lower gap endpoint from 60 to 61 in GapAt, using a hit on W in place of a hit on R, and adding a point to the example's E. Rejection means that the present proof fails after those changes.

OpenAI Codex and its agents developed and checked this supplement, including a separate internal AI review of the statement and its correspondence to the paper. No human review or external verdict is claimed.
