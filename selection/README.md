# Selecting and exchanging edges in Erdős problem 644

**Fernando Moreno Ruiz · 26 December 2026 · Partial results for the seven-edge question**

[Selection](selection.md) · [Exchange](exchanges.md) · [Lean sources and verification](lean/README.md)

Assume that any seven or fewer edges of a finite uniform family can be met by at most two points. The papers study the restrictions this imposes if the transversal number of the whole family exceeds three quarters of the edge size by a fixed positive fraction.

1. [Selection with a marked edge](selection.md). We give an explicit deficit bound on the number of vertices of a marked edge occurring in surviving pairs, minimized over selections of at most six edges. Keeping any such minimizing selection, one can obtain a subfamily without a two-point transversal using at most eleven edges in the stated range. This preserves the selection. A separate known bound of nine allows a free choice.
2. [Exchanges and coupled replies](exchanges.md). We choose a minimum witness with simultaneous constraints on pairs missing one or two edges. A coupling inspired by the finite proof of Carlos Ibáñez Sánchez excludes a four-edge configuration when the global minimum is nine and restricts a fifth edge when it is eight. The paper includes the obstruction to one proposed interval argument.

Neither note shows that the required configurations always exist. Neither settles the conjecture. The two notes use separate equation numbering and local notation. The written proofs distinguish the [54 checked Lean declarations](lean/verified.txt) from arguments outside the formalization. The Lean source comments are in Spanish.

Fernando Moreno Ruiz directed the project. OpenAI Codex (GPT-6 family) and its agents developed and wrote the arguments and code and conducted independent AI reviews. We make no priority or human peer review claim.
