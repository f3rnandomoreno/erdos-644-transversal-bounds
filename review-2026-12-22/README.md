# Erdős 644 · Notes for the second reading

These notes address three existing submissions. The manuscript links identify the exact versions under review. Equation and page numbers below refer to those versions. Each request can be checked separately in [review.pdf](review.pdf).

| Submission and source | Pages in review.pdf | What to check | Program |
|---|---|---|---|
| [dyag9m](https://erdosproblemaday.com/submission/dyag9m) · [seven.pdf](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/c32f5556a439608a28340d6b37b1e0eadff7af47/seven.pdf) | 1 | Section 8, seven inequalities with a single reply H and integer rounding | [seven_rows.py](seven_rows.py) |
| [pevrcm](https://erdosproblemaday.com/submission/pevrcm) · [structure.pdf](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/1a40a4c22ea4da921ff4d5965ba1e3670b06c0a8/structure.pdf) | 2 | Lemma 4 as a finite statement, exact gap and small exhaustive tests | [halves.py](halves.py) |
| [5e55xt](https://erdosproblemaday.com/submission/5e55xt) · [energy.pdf](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/6a2b1a2188e53467eba0d47b5081f502b583eb6b/energy.pdf) | 3–4 | Corollary 8, fractional bound, and Corollary 9, separation, for one explicit hypergraph | [energy22.py](energy22.py) and [p7.py](p7.py) |

## Reproduce the four checks

Use Python 3.10 or later with assertions enabled. All four programs use only the standard library, run offline and require no input files. From this directory run

```sh
python3 -I -B run.py
```

This runs each program in a separate process and compares its output with [expected.txt](expected.txt). Each program can also run on its own with the command on its page. To rebuild the PDF, run `tectonic review.tex` with the sources together. The prebuilt PDF is included.

## What the checks establish

- **A.** Close the intervals in Lemma 10. The intersection of the box in $(x,b,d,\epsilon)$ with the sum hyperplane has eight vertices. A point with two coordinates off their endpoints admits a two-sided perturbation. For a fixed profile, after capping $h_W$, the trace pair $(h_B,h_E)$ lies in the rectangle with sides $v,v'$ cut by $h_B+h_E\le8$. Since both sides are below 8 and their sum is 9.4, its five vertices are $(0,0),(v,0),(v,8-v),(8-v',v'),(0,v')$. Three independent intervals give eight endpoint choices. All 40 choices depend affinely on the profile. Thus 320 evaluations suffice for these affine inequalities over the entire relaxation. The code also tests the effect of removing the gap or exchanging the two budgets. The counterexamples to those changes are scalar profiles.
- **B.** The proof on page 2 gives the result for general parameters. The exact gap at $n=4096$ is $505/1179648$. A direct enumeration of triples on eight points tests the strict condition and two equality cases. A separate deletion test attains the full loss of two points.
- **C.** The hypergraph has 22 vertices and 323,344 edges specified by one parity condition. Only 22 edges carry positive probability. The code checks all 497,420 nine-sets, both fractional certificates, the independent-sampling identity including the diagonal, and directed separation. A duplicate atom breaks both the marginal and separation tests.
- **D.** The local two-point property follows from the classification on page 4 and its parity argument. The script exhausts the 6,127 maximal intersecting triple families on seven labels, checks all 128 masks on each plane and provides a failing control at $m=2$.

[Reading guide](CHECKPOINTS.md) lists the dependencies which still need scrutiny in the full proofs. The notes supply checks of specified steps. The general asymptotic and limit questions remain open here.

## Credit and scope

The example uses the parity construction in [Fon-Der-Flaass, Kostochka and Woodall, Discrete Mathematics 207 (1999), 277–284](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf). Their Theorem 1 treats $m\ge10$. The [Erdős Problem a Day report](https://www.erdosproblemaday.com/report/644) treats $m=3$ computationally and supplies the miss-set reduction. We use that known instance to exhibit an optimal law and supply a separate finite check. We claim no priority for the construction or the parameter case.

Fernando Moreno Ruiz directed this project. OpenAI Codex and its AI subagents prepared the notes and code. Separate AI readers reviewed the arguments and checked the computations. These checks do not constitute human peer review or formal verification. The original papers retain their own credits.
