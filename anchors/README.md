# A four-anchor obstruction for the seven-edge transversal problem

**Partial results on Erdős 644(i) · review draft**

For every positive multiple k of 1120, the construction gives a k-uniform family with τ = 4k/5. Its unique six-row list of maximum degree at most three, up to permutation, supplies six anchors. Each of the 15 choices of four distinct anchors admits a covering pair after any three further rows are added. Each of the 20 choices of three distinct anchors can be extended to a list of seven rows with no covering pair.

The family fails global P₇. This limits a strategy that retains four anchors from the specified minimum. Erdős 644(i) remains open here.

The [paper](paper.pdf) gives the general proof in Sections 2–5. Section 6 includes an auxiliary criterion for two fixed vetoes on a fixed ground set. The Python certificate checks finite instances. No Lean certificate is claimed.

Fernando Moreno Ruiz directed the project. OpenAI Codex developed the proofs, generated and checked the witnesses, and prepared the manuscript. No human verification or priority is claimed.

## Reproduction

Run these commands in a clean copy of this directory with a POSIX shell and Python 3.10 or later (tested with 3.14.7). The scripts use only the standard library. The last command requires Tectonic with a populated local TeX cache (tested with 0.17.0).

```sh
set -eu
shasum -a 256 -c SHA256SUMS
python3 -B verify.py
mkdir build
python3 -B generate.py build/generated.json
cmp build/generated.json witnesses.json
for k in 2240 4480
do
    python3 -B generate.py "build/$k.json" "$k"
    python3 -B verify.py "build/$k.json"
done
tectonic -C --outdir build paper.tex
```

The generated certificate at k = 1120 should match the supplied bytes exactly. All scratch files go in `build`. The rebuilt PDF uses `style.tex` and `references.tex`. Its metadata may vary.

Expected output from `python3 -B verify.py`

```text
k = 1120  45 obligations, 462 multiplicities, 20 triples + 1 free list passed
Rejected size - row size or ground
Rejected pair - covering pair exists
Rejected missing - triple coverage
```

## Certificate format

Point indices run from 0 to 2k−1. Rows are hexadecimal integers with point zero at the least significant bit. The twenty equal blocks are ordered lexicographically by three-element subsets of 123456. The eight cells in each block have indices 0 through 7 in binary order. Mark the first half of each cell, plus the next two points of each nonzero cell in block 123. The `triples` object gives four additional rows for each sorted three-digit key, in order F then the three indexed rows in increasing order. The `free` list contains seven additional rows in order of nonzero binary vectors.

The verifier reconstructs the six anchors, marks and required sets independently. It checks the only possible multiset of six anchor positions after the modular reduction. It checks membership and the absence of a common hitting pair on each of 21 lists by intersecting the rows missed by each point. Repetition and diagonal pairs are included. The negative tests corrupt a row, replace a list by seven copies of a valid row, and remove a triple. The tests certify these witnesses. The unrestricted quantifiers in the theorem rely on the written proof.
