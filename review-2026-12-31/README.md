# Six-row minima and the four-anchor obstruction

**Fernando Moreno Ruiz · 31 December 2026 · Partial results on [Erdős 644(i)](https://erdosproblemaday.com/problem/644)**

The target is a transversal of size at most (3/4+o(1))k under the condition that any seven or fewer rows admit a covering pair. For a prospective obstruction write τ>T. On six-row lists of maximum degree at most four, let q be the minimum number of points of degree four. Put d=k−T, λ=4T−3k and ρ=3d−q.

## What changes in the argument

1. **Start with [Pressure](../pressure/paper.pdf).** Its four-row estimate applies to a prescribed quartet with empty intersection when q>0. To reach the target one must still cover the residual live traces within the available budget or rule out the obstruction.
2. **Apply [Spreading](../spreading/paper.pdf).** Each pair with intersection of size at most ⌈k/2⌉ extends to such a quartet of union size at least 3T+1−⌈k/2⌉. For 3k+2≤4T≤4k this forces q=0 or 10T+2q<9k. Thus a positive minimum obeys λ<2ρ. The proof leaves the zero case and smaller positive minima open.
3. **If a second minimum has four active positions,** read [Saturation](../saturation/paper.pdf) and the [supplement](../saturation-v2/paper.pdf). For d>λ+2ρ the new strict slack theorem requires no further assumption on β. On k+T points when λ<d the comparison theorem rules out four active positions at a pair minimum. A four-position example for the first minimum explains why both minima matter.
4. **If the minimum is zero,** [Anchors](../anchors/paper.pdf) and its [supplement](../anchors-v2/paper.pdf) show that retaining four of the six positions in every seven-row test can lose decisive information. The weighted construction works for every k≥97. It is intersecting, has density tending to 1/2 and fails the full seven-row condition. It gives no counterexample to the conjecture.

## External and formal checks

| Original or supplement | External status on 31 December 2026 | Local checks and scope |
|---|---|---|
| [Pressure](../pressure/README.md) | [259wzb](https://erdosproblemaday.com/submission/259wzb) · VERIFIED for necessary conditions | 30 Lean axiom reports and an altered conclusion rejected |
| [Spreading](../spreading/README.md) | umyhzk · submitted | Both theorems in Lean, including a separate restatement |
| [Saturation](../saturation/README.md) | [tyzqep](https://erdosproblemaday.com/submission/tyzqep) · PARTIAL pending a second reading | Five Lean auxiliaries and a finite mask count. The replacement and limiting proofs remain written. |
| [Saturation supplement](../saturation-v2/README.md) | vvtggj · submitted | Both new theorems in Lean, plus examples for 203 ranks and 25 types of possible new pairs |
| [Anchors](../anchors/README.md) | [5pfhbu](https://erdosproblemaday.com/submission/5pfhbu) · PARTIAL pending a second reading | Explicit witnesses and finite checks in Python |
| [Anchors supplement](../anchors-v2/README.md) | z45hdv · submitted | Lean criteria for protection under explicit hypotheses, uniqueness, arithmetic and failure. Construction, resistance, density and fractional number are written proofs. |

The two original PARTIAL readings identified no gap. The three submission acknowledgements do not confer an external verdict. The two supplements are mathematical extensions of the respective originals.

## Reproduce the six packages together

Run the following command at the repository root with a POSIX shell, git, sha256sum, Python 3.10 or later and elan.

```sh
sh review-2026-12-31/replay.sh
```

The [script](replay.sh) checks each SHA-256 manifest, regenerates and checks the five original anchor instances, checks the new point sets and layer examples and runs all five Lean verifiers. It uses Lean 4.36.0 commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Each new verifier compiles its proof sources in a fresh temporary directory and tests two deliberately altered proofs. Pressure is compiled again when used as a dependency.

By default the script runs Lake in anchors-v2 to obtain the pinned environment. To reuse an already populated environment, export LEAN_PACKAGES pointing at its absolute .lake/packages directory and LEAN_BIN pointing at the Lean executable. The combined test was run using this second mode. The certificates, precise assumptions and individual commands are linked above.

Fernando Moreno Ruiz directed the project. OpenAI Codex with native AI agents developed and checked the arguments, prepared the papers and ran the software. Claude Opus 5.5 assisted earlier stages, including the almost-core work. Individual papers and package notes give the detailed credits. No independent human verification or absolute priority is claimed.
