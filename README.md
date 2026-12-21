# Transversal bounds for Erdős problem 644

**Fernando Moreno Ruiz · 21 December 2026 · Partial results for review**

Let $P_r$ mean that every subfamily of at most $r$ edges of a $k$-uniform hypergraph has a transversal of size at most two. Let $f(k,r)$ be the maximum possible transversal number of the whole family.

| Result | Write-up | Comparison |
|---|---|---|
| $f(k,7)\le\lceil 21k/25\rceil+1$ for every $k\ge1$ | [Main paper](seven.pdf) · [LaTeX](seven.tex) | The coefficient decreases by $1/1100$ from [Crick's $37/44$](https://github.com/Keven-Crick/erdos-644-property-7-2-upper-bound). |
| $f(k,8)\le\lceil 4k/5\rceil$ for $k\ge2$, and $f(1,8)=2$ | [Companion paper](eight.pdf) · [LaTeX](eight.tex) | For $k\ge2$ the integer bound saves one point, or two if $5\mid k$, over [Crick's $\lfloor4k/5\rfloor+2$](https://github.com/Keven-Crick/erdos-644-property-r2-transversal-bounds). |

Both proofs allow infinite families. If the test is only on exactly $r$ distinct edges, take the maximum of the bound and $r-1$. The papers leave open the conjecture $f(k,7)=(3/4+o(1))k$ and the general existence of the limits for fixed $r$. See [problem 644](https://erdosproblemaday.com/problem/644) and [Thomas Bloom's entry](https://www.erdosproblems.com/644).

## How to read the main proof

Every time the proof uses a small set of points, an assumed counterexample supplies an edge missing the set. Thus if $s$ fixed edges have no common point, it is enough to place their transversal pairs inside $7-s$ small blocks. One more edge per block would leave at most seven edges with no transversal pair. The challenge is to arrange the blocks within the budget for every possible reply.

1. **Sections 1–3** scale an edge to size 25 and the budget to 21. Minimize the ordered intersection sizes of three edges with no common point. Repeat the argument under a restriction on the second entry.
2. **Sections 4–5** compare replies in two orientations, using a stronger second-reply estimate and three cross tests. Both minimizations force the second entry above $9.4$. The restricted one therefore excludes every pair intersection in $(8,9.4]$.
3. **Section 6** uses the nesting of two prescribed sets to obtain a triple with union size at most $42+2/3$.
4. **Sections 7–8** use three colours. A point in a double region has one possible colour. A private point has two options. Counting presences and absences turns the assignment into a matching problem with seven inequalities. The gap bounds the final reply and a parity argument gives integer blocks.

The construction builds on [Fon-Der-Flaass, Kostochka and Woodall](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf), [skyvegetable666](https://github.com/skyvegetable666/erdos-644-11-over-13/blob/main/PROOF.md), [Xiang](https://aixiv.online/abs/2612.03865), and especially the adaptive cross tests of [Keven Crick, v1.3.0](https://github.com/Keven-Crick/erdos-644-property-7-2-upper-bound). Crick's integer bound $\lceil37k/44\rceil$ can be stronger for small $k$. The main paper saves at least one point for every $k\ge2200$. Xiang's earlier coefficient $21/25$ concerns eight edges.

## Reproducing the checks

Both mathematical arguments are given in the papers. These optional programs test separate steps. Reading the arguments is still necessary to verify the choice of edges, the quantified statements and how the steps fit together.

~~~sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B checks/run.py
~~~

Tested with Python 3.13.11 and 3.14.7, using z3-solver 5.5.0.0. Only the two linear arithmetic checks need Z3. After installation the checks run offline. Each script can also be run directly for details.

| Program | Expected checks |
|---|---|
| [covers.py](checks/covers.py) | Enumerate the allowed anchor incidences and all block options for every relevant pair, including the two orientations. 25 covers, 177 pairs, 286 assignments. |
| [reduction.py](checks/reduction.py) | 103 groups of rational linear implications through the gap. Test the consistency of each group of premises before looking for a counterexample. |
| [marking.py](checks/marking.py) | Six groups of rational checks for the nested sets, the union, the last query and all seven inequalities including rounding. |
| [colours.py](checks/colours.py) | For $1\le k\le6$, build actual blocks by matching and test the pairs directly. 32,062 trace profiles, 43,980 admissible assignments, 440,427 pairs. |
| [eight.py](checks/eight.py) | Integer residue classes, the exceptional five-block certificates, 420,225 Hall inequalities for $2\le k\le30$, and the convention examples. |

The expected last line is **All 5 checks passed. Detected 19 deliberate changes.** These negative controls include deleting a needed assignment, losing a private part of a contact and weakening a strict inequality. Counterexamples in a scalar relaxation need not be realizable hypergraphs.

To rebuild the PDFs with Tectonic (tested with 0.17.0), run

~~~sh
tectonic seven.tex
tectonic eight.tex
~~~

## Contributions and status

Fernando Moreno Ruiz initiated and directed the investigation, suggested looking at natural systems and requested publication. OpenAI Codex (GPT-6 family) and AI subagents developed the arguments, wrote the papers and programs, ran the checks and performed adversarial reviews. These included GPT-6.3 Astra, GPT-6.2 Astra and GPT-6.2 Sol. A discussion of [nested plant–animal networks](https://pubmed.ncbi.nlm.nih.gov/12881488/) suggested asking which assignments can be interchanged. The three-colour lemma is purely combinatorial.

These results are offered for scrutiny. No independent human review, formal verification of these papers or exhaustive priority check is claimed.
