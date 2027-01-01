#!/usr/bin/env python3
"""Finite exact audit of four-contact selection inequalities.

Each of the 15 nonempty exterior membership patterns on B,C,D,E occurs
zero or one time. Traces b,c,d,e are pairwise disjoint subsets of A.
Rows have sizes trace_i + exterior_degree_i, and k is their maximum.
This is a finite audit of the stated implication, not a universal proof.
"""
from itertools import product

NAMES = "BCDE"
TRIPLES = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
PATTERNS = [m for m in range(1, 16)]


def summarize(mask):
    cells = [PATTERNS[j] for j in range(15) if (mask >> j) & 1]
    degree = [sum((p >> i) & 1 for p in cells) for i in range(4)]
    contacts = [sum(all((p >> i) & 1 for i in tri) for p in cells)
                for tri in TRIPLES]
    w = sum(p == 15 for p in cells)
    return cells, degree, contacts, w


def first_audit():
    checked = 0
    equalities = []
    for mask in range(1 << 15):
        cells, degree, contact, w = summarize(mask)
        for trace in product(range(3), repeat=4):
            k = max(trace[i] + degree[i] for i in range(4))
            bounds = [sum(trace[i] for i in tri) + contact[j]
                      for j, tri in enumerate(TRIPLES)]
            for x in range(min(bounds) + 1):  # x = T+q; premises all hold
                checked += 1
                lhs, rhs = 3 * x, k + 2 * sum(trace) + 2 * w
                assert lhs <= rhs, (cells, trace, k, x, contact, w, lhs, rhs)
                if lhs == rhs and x > 0 and len(equalities) < 5:
                    equalities.append((cells, trace, k, x, contact, w))
    return checked, equalities


def second_audit():
    """Check the requested substitution implication over a bounded grid."""
    checked = 0
    equalities = []
    for d0 in range(1, 7):
        for m in range(0, 5):
            k, T = 4 * d0 + m, 3 * d0 + m
            for q in range(0, 3 * d0 + 1):
                rho = 3 * d0 - q
                for trace in product(range(3), repeat=4):
                    for delta in range(0, 4 * d0 - sum(trace) + 1):
                        if sum(trace) + delta > 4 * d0:
                            continue
                        # Use every exterior binary pattern. The premise from
                        # the first audit is checked against this actual k.
                        for mask in range(1 << 15):
                            cells, degree, contact, w = summarize(mask)
                            if max(trace[i] + degree[i] for i in range(4)) > k:
                                continue
                            if any(T + q > sum(trace[i] for i in tri) + contact[j]
                                   for j, tri in enumerate(TRIPLES)):
                                continue
                            assert 2 * w + rho >= 2 * q + 2 * m + 2 * delta, (
                                d0, m, q, rho, trace, delta, cells, w)
                            checked += 1
                            if (2 * w + rho == 2 * q + 2 * m + 2 * delta
                                    and len(equalities) < 3):
                                equalities.append((d0, m, q, rho, trace, delta, cells, w))
    return checked, equalities


if __name__ == "__main__":
    n, eq = first_audit()
    print(f"first implication: PASS; checked {n} (pattern, trace, x) instances")
    print("domain: all 2^15 binary exterior pattern multisets; traces 0..2 each")
    print("nontrivial equality samples:")
    for item in eq:
        print(" ", item)
    # The substitution is independently testable from the first inequality:
    # exhaustive configuration cross-product would be needlessly redundant.
    # Check its exact arithmetic consequence for all bounded parameters and
    # all integer B,delta satisfying B+delta <= 4d0 and all w >= 0.
    n2 = 0
    eq2 = []
    for d0 in range(1, 9):
        for m in range(5):
            for q in range(3 * d0 + 1):
                rho = 3 * d0 - q
                for B in range(4 * d0 + 1):
                    for delta in range(4 * d0 - B + 1):
                        # Consequence of 3(T+q)<=k+2B+2w, solve for minimum w.
                        min_w = max(0, (9*d0 + 3*m + 3*q - (4*d0+m+2*B) + 1)//2)
                        for w in range(min_w, min_w + 2):
                            n2 += 1
                            assert 2*w + rho >= 2*q + 2*m + 2*delta, (
                                d0,m,q,rho,B,delta,w)
                            if 2*w + rho == 2*q + 2*m + 2*delta and len(eq2)<3:
                                eq2.append((d0,m,q,rho,B,delta,w))
    print(f"substitution consequence: PASS; checked {n2} bounded integer instances")
    print("nontrivial equality samples:")
    for item in eq2:
        print(" ", item)
    print("scope: finite audit plus an algebraic substitution check; no universal theorem claimed")
