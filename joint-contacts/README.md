# Joint contacts in six-row lists

Fernando Moreno Ruiz · 1 January 2027 · Partial results on [Erdős 644(i)](https://www.erdosproblems.com/644)

[Article, nine pages](paper.pdf) · [LaTeX](paper.tex) · [Proof checker](verify.py) · [Checksums](SHA256SUMS)

## Scope

Take a finite family of k-sets with transversal number above T, where ⌈k/2⌉ ≤ T ≤ k, and a fractional cover of weight at most 2+δ, with δ ≥ 0. Fix the T−⌈k/2⌉ heaviest points. The rows avoiding them admit a six-row list of maximum degree four. For any such list, let U be its positive-weight quadruple points. Compare with any six admissible lists of the original family, allowing repeated rows and lists. Write C for the number of points of U of degree three in every comparison. For each comparison charge all its quadruple points once and the ones in U a second time. Let P be the total charge.

**T ≤ 3k/4 + (k mod 2)/2 + (C+P)/6 + 4kδ.**

[MassSix.uniform](MassSix.lean) formalizes this order of choice. [MassUnion](MassUnion.lean) allows any number of comparisons from three onwards. [MassLists](MassLists.lean) gives a different bound under a multiplicity hypothesis. [MassRatio](MassRatio.lean) uses one probability measure for all comparisons.

With the seven-row property, a second argument gives simultaneous lower bounds for contacts after two successive vetoes. See [PriceInvoice.choose](PriceInvoice.lean), [PriceTogether.all](PriceTogether.lean) and [MassMask.together](MassMask.lean). The second argument has its own budget for the heavy set. Proposition 2 concerns positive minima only.

The universal three-quarter bound remains open. These results do not guarantee a cover of weight 2+o(1) or six comparisons with C+P=o(k). The common points need not have partners covering all remaining positions.

## Replay

Use a full checkout of the repository. From this directory with Lean 4.36.0, matching leanchecker and Python 3.10 or newer, run

```sh
sha256sum --check SHA256SUMS
python3 -I -B check.py
python3 -I -B centres.py
python3 -I -B weights.py
lake exe cache get
lake env python3 -I -B verify.py
```

When the pinned dependencies are already on LEAN_PATH, the final command can be run directly as `python3 -I -B verify.py`. The verifier checks the Lean revision and hashes of 74 shared sources, compiles all 119 modules in a temporary directory with warnings as errors, checks the [123 local dependency reports](axioms.txt) and replays 45 local modules. Across 337 reports only propext, Classical.choice and Quot.sound are allowed. Moves contains definitions and has no reports. All 27 specified proof mutations must fail with expected diagnostics, including the change from 48 to 47 in the doubled six-list inequality. Failure of a modified proof does not refute its statement.

The three finite scripts supplement the proofs. They audit four-trace inequalities, small weighted centre systems, budget splits and losses. The formal statements use rational weights. Section 9 of the article identifies the principal declarations and credits. The additional Lean files include auxiliary projections, refinements and growth statements. To rebuild the PDF run `pdflatex -no-shell-escape -halt-on-error paper.tex` twice with TeX Live.

Fernando Moreno Ruiz directed the work. OpenAI Codex and native agents developed and checked the proofs, reconstructed sources and prepared the paper. Native GPT-6 Luna agents performed finite checks and separate mathematical reviews. Claude Opus 5.5 assisted earlier anchor work. No new Opus run, independent human review or absolute priority is claimed.
