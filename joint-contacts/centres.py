#!/usr/bin/env python3
"""Exact finite audit of the weighted-centre counting budget.

Enumerates small integer weights, U, and incidence patterns. Z consists of
z top-weight points; U is exterior to Z; each point of Z is assigned to at
most one D_i. Every exterior point chooses an arbitrary subfamily of L_i.
The audit does not establish the unrestricted theorem.
"""
from itertools import product


def masks(n):
    return range(1 << n)


def run():
    checked = 0
    equality = None
    examples = 0
    for n in range(1, 4):
        for z in range(1, 3):
            for o in range(1, 3):
                for weights in product(range(1, 4), repeat=z + o):
                    zw, ew = weights[:z], weights[z:]
                    mu = max(ew)
                    # Z is a valid top-z set (ties are allowed).
                    if min(zw) < mu:
                        continue
                    # assignment 0 means a Z point is outside A; i+1 puts it
                    # in D_i. This enforces multiplicity at most one in Z.
                    for assign in product(range(n + 1), repeat=z):
                        dsize = [assign.count(i + 1) for i in range(n)]
                        dweight = [sum(zw[j] for j, a in enumerate(assign) if a == i + 1)
                                   for i in range(n)]
                        # Choose U from the exterior points.
                        for umask in masks(o):
                            U = [j for j in range(o) if umask >> j & 1]
                            # Each U point has an arbitrary membership mask
                            # in L_1,...,L_n, covering all simultaneous traces.
                            for memberships in product(range(1 << n), repeat=len(U)):
                                common = sum(m == (1 << n) - 1 for m in memberships)
                                outside = [sum(not (m >> i & 1) for m in memberships)
                                           for i in range(n)]
                                # δ is enumerated in thirds so 3δ is integral.
                                for delta3 in range(0, 7):
                                    omegaZ = sum(zw)
                                    omegaU = sum(ew[j] for j in U)
                                    if omegaZ > omegaU + delta3:
                                        continue  # ω(Z) ≤ ω(U)+3δ
                                    if any(sum(ew[U[j]] for j, m in enumerate(memberships)
                                                   if not (m >> i & 1)) > dweight[i] + delta3
                                           for i in range(n)):
                                        continue  # ω(U\L_i) ≤ ω(D_i)+3δ
                                    checked += 1
                                    lhs = common + sum(dsize) + (n + 1) * delta3
                                    assert lhs >= z * 1, (n,z,o,weights,assign,U,
                                                          memberships,delta3,lhs)
                                    if lhs == z and equality is None:
                                        equality = (n,z,o,weights,assign,U,
                                                    memberships,delta3,lhs)
                                    examples += 1
    return checked, examples, equality


if __name__ == "__main__":
    checked, examples, equality = run()
    print(f"weighted counting inequality: PASS; checked {checked} admissible instances")
    print("enumeration: n=1..3, z=1..2, exterior size=1..2, weights=1..3, 3δ=0..6")
    print("both weight hypotheses use exact sums of the enumerated point weights")
    print("A∩Z assignments include the fully disjoint case; each Z point enters at most one D_i")
    print(f"admissible cases evaluated: {examples}")
    print(f"tight equality example: {equality}")
    print("scope: finite audit of the stated small domain; no unrestricted theorem claimed")
