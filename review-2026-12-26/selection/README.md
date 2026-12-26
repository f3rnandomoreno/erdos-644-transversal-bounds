# A reading guide to selection and exchange

This guide covers [§§7–8 of the selection note](../../selection/selection.md#7-updating-the-endpoints-after-each-choice) and the [exchange note](../../selection/exchanges.md) at revision `8fe246f3ae9f563ec87a366e42da72de3b3115da`. Both papers concern finite families. Their conclusions are necessary conditions and conditional exclusions. The existence step needed for the asymptotic upper bound in Q1 remains open.

* [Selection, §§7–8](selection.md) gives proofs of (7)–(10) and the intermediate and final inequalities. It identifies exactly where the Lean results for the initial selection stop and why the fixed family must be retained in every comparison.
* [Exchange, annotated edition](exchanges.md) keeps the original equation numbers and places notes beside the relevant arguments. The notes identify the 13 exchange and eight coupling declarations, distinguish their hypotheses from the applications, and supply details of the written steps, including the appendix.

**Two minima.** In the first paper $u$ counts the fewest edges one must add to a prescribed family. In the second, $m$ counts all edges in a smallest witness anywhere in $H$. The first paper uses $m$ for a different quantity, the minimum endpoint count on a marked edge. Only the global witness minimum in the second paper gives $P_{m-1}$ throughout $H$.

## Reproducing the formal check

From the repository root with Python 3.10 or later and Lean 4.36.0 available through elan, use the [pinned Lake project](../../selection/lean/lake-manifest.json). The checksum command uses `shasum`. On Linux, `sha256sum -c SHA256SUMS` also works.

```sh
set -eu
cd selection
shasum -a 256 -c SHA256SUMS
cd lean
lake exe cache get
lake env lean --version
python3 -B verify.py > replay.txt
diff -u verified.txt replay.txt
tail -n 1 replay.txt
```

If a local Lake project already provides the same toolchain and dependency revisions, the following alternative starts at the repository root and takes `LEAN_PROJECT` to be that project's directory.

```sh
set -eu
sources="$PWD/selection/lean"
cd "$LEAN_PROJECT"
lake env lean --version
lake env python3 -B "$sources/verify.py" --in-env > replay.txt
diff -u "$sources/verified.txt" replay.txt
tail -n 1 replay.txt
```

The local replay for this guide exited with status 0 and matched [the recorded output](../../selection/lean/verified.txt) byte for byte. The expected last line is `54 declarations checked.`

The [verifier](../../selection/lean/verify.py) concatenates the common definitions and four modules in dependency order, dropping their local import lines. Lean elaborates that source and prints axiom dependencies for 23 `Fano`, 10 `Anclaje`, 13 `IntercambioPrivadas` and 8 `Acople` declarations. The expected lists are `propext`, `Classical.choice` and `Quot.sound`, with `Classical.choice` absent for `Acople.barrera`. The count refers to named axiom queries. Definitions and helper lemmas also elaborate. The verifier does not compare the prose with the statements or verify the arguments marked **Written** here.
