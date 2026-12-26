# Checking the selection and exchange results

Use Python 3.10 or later and Lean 4.36.0 via elan. The Lake manifest pins Mathlib and its dependencies. In this directory run

```sh
lake exe cache get
python3 -B verify.py
```

For an existing environment with the same toolchain and Mathlib revision, run `python3 -B verify.py --in-env` with its LEAN_PATH. The verifier combines the definitions and the four modules in dependency order, dropping only the local import lines. Lean elaborates the resulting source from scratch. The verifier checks 54 named declarations against their expected axiom lists. See [the recorded output](verified.txt).

The [selection note](../selection.md) and [exchange note](../exchanges.md) distinguish the formal results from the written arguments. In particular, the four-set graph cover is an input to the abstract coupling results. Neither open question is claimed as a Lean theorem.
