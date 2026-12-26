# Lean supplement to Anchored almost-cores and fractional covers under P₇

**Fernando Moreno Ruiz · 26 December 2026**

This supplement supports [entry 3t79vm](https://erdosproblemaday.com/submission/3t79vm). The [paper](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/f68ffe4219ac92bb4cdc1deabe90e2499305ba25/cores/cores.tex) is unchanged.

## Scope of the proofs

All names below belong to the namespace `Erdos644`. The finite family satisfies P₇ when every subfamily of at most seven edges has a transversal of size at most two.

* `local_prop` and `local_prop_replies` handle the six queries. `main_theorem` proves the anchored bound under the structural assumptions of Theorem 1, including the cost of excluding low-degree vertices when the exceptional set is nonempty. The existence of such a core in arbitrary families remains a separate question.
* On a finite ground set, `frac_bound`, `frac_plus_le_two` and `frac_plus_ge_two` prove the bounds (F) and (F⁺) for each fractional cover. The first finite inequality of the corollary appears in `frac_cor`. The ordered-field statements apply to real weights.
* `complete_P7` proves the local condition for the complete example. The combined equality statements `equality_prop` and `equality_family` use rational weights. The individual lemmas `complete_uniform_cover` and `complete_cover_ge` also apply to real weights.

The package leaves out the general minimization defining the fractional transversal number, the separate equality substitution in the corollary, the external 157/187 estimate and the asymptotic argument. The general questions in Erdős 644 remain open in this work.

## Reproduction

Use Lean 4.36.0 with the included manifest pinning Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory, with elan installed, run

```sh
lake exe cache get
lake build Erdos644
lake env lean Auditoria.lean > audit.log
grep 'depends on axioms' audit.log | diff -u checked.txt -
```

[Auditoria.lean](Auditoria.lean) prints the statements and their axiom dependencies. [The expected output](checked.txt) lists the 18 audited declarations. Each uses only `propext`, `Classical.choice` and `Quot.sound`. The comments in the sources are in Spanish.

Fernando Moreno Ruiz directed the project. Claude Code agents using Claude Opus 5.5 developed the Lean proofs. OpenAI Codex packaged and checked them, with a separate AI review of the correspondence to the paper. We make no claim of human peer review.
