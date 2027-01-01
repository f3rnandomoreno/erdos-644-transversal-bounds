# Successive vetoes at the three-quarter threshold

Fernando Moreno Ruiz · 1 January 2027 · Partial result for [Erdős 644(i)](https://www.erdosproblems.com/644)

[Article](paper.pdf) · [LaTeX](paper.tex) · [Lean proof](ExteriorChain.lean) · [Verifier](verify.py)

Assume P7 and resistance through the integer T. Rows have size at most k. Fix any list of six original rows of maximum degree four and let q count its degree-four points. For any set Y with |Y| ≤ k+T+c and nonnegative integers u,c, suppose

**k+3+6u ≤ 2T and 231k+q+159c+1188u+186 < 309T.**

Against three successive vetoes of at most u points each, one can choose three rows, each avoiding its own veto, sharing a point outside Y. The vetoes may depend on earlier choices. The common point may depend on the final veto. The original list need not survive the first veto.

For T ≥ 3k/4 and q,c = o(k), every fixed 0 < η < 1/1584 permits u = floor(ηk) for sufficiently large k. The article gives an arbitrary-support version and separates internal and external veto costs. This combines [contact after a veto](../successive-replies) and [support transfer](../transfer-barrier). A conflicting upper bound in the general case is missing. The universal three-quarter question remains open.

## Verification

From this directory in a full checkout, using Lean 4.36.0, matching leanchecker and Python 3.10 or newer, run

```sh
sha256sum --check SHA256SUMS
lake exe cache get
lake env python3 -I -B verify.py
```

If the pinned dependencies are already on LEAN_PATH, the last step can be run directly as `python3 -I -B verify.py`. The script checks 102 imported source hashes, builds 103 modules, compares four local reports with [axioms.txt](axioms.txt), replays ExteriorChain and requires three expected rejections. The mutations check proof sensitivity. The asymptotic deductions are written in Section 3. Run `pdflatex -no-shell-escape -halt-on-error paper.tex` twice to rebuild the article.

Fernando Moreno Ruiz directed the work. OpenAI Codex developed the argument and prepared and checked the proof and article. GPT-6 Luna agents explored alternatives and reviewed the initial substitution. Earlier anchor work used Claude Opus 5.5. Section 4 identifies the previous results and credits Plasma AI.
