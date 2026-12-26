# Four supplements for the review of Erdős 644

Fernando Moreno Ruiz · 26 December 2026

These supplements address four existing submissions. The guides distinguish the written proofs from computational checks and conditional formal statements. OpenAI Codex agents prepared and checked the material. The independent readings here were by separate AI agents. No external verdict or human peer review is claimed.

| Entry | Where to start | Limits of the checks |
|---|---|---|
| [g4bmp7](https://erdosproblemaday.com/submission/g4bmp7) | [Annotated exchanges](selection/exchanges.md) and [selection §§7–8](selection/selection.md) | The annotations identify each relevant declaration or written argument. The original 54 Lean queries are unchanged. |
| [eykr3f](https://erdosproblemaday.com/submission/eykr3f) | [Second proof check, including §§2–3](scores/README.md) and [Rounding.lean](scores/Rounding.lean) | The formal rounding implication assumes the simplex fixed-point theorem and uniform separation. The guide proves separation and gives an elementary proof of the seven-position constant. |
| [rf42vf](https://erdosproblemaday.com/submission/rf42vf) | [Map of §§1–7](refined/README.md) and [new joint test](refined/joint.py) | The 421 rational certificates end at Corollary 10. The extra test keeps both witnesses through the scalar comparison in Lemma 11. Edge existence and the incidence-to-scalar reductions require the paper. |
| [ed5x86](https://erdosproblemaday.com/submission/ed5x86) | [Load bounds and proof guide](cosets/README.md) and [Loads.lean](cosets/Loads.lean) | The arithmetic, load counting and Fano argument are formalized. The binary placement and short-representative arguments remain written. [Version 5.1](../cosets/cosets.pdf) clarifies the nonempty case in Remark 15. |

## Replay

From the repository root, use Python 3.14 with the pinned Z3 dependency, elan, Lean 4.36.0, Mathlib and shasum. The commands below use the repository's existing project for Mathlib. If an equivalent project is already populated, set LEAN_PROJECT to its absolute path and omit the cache download. The script compares the manifests and toolchain files.

~~~sh
python3 -m venv .venv-review
.venv-review/bin/python -m pip install -r requirements.txt
(cd cores-lean && lake exe cache get)
PYTHON="$PWD/.venv-review/bin/python" sh review-2026-12-26/replay.sh --full
~~~

Omitting the flag skips only the 17,652,116-check coset sweep. The script compares the three sets of Lean outputs with the expected axiom reports and runs the finite checks linked to the guide. The SHA-256 manifest covers the supplements. This is supplementary material for restricted or partial results on the [seven-edge problem](https://erdosproblemaday.com/problem/644).
