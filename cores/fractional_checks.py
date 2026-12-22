"""Finite checks for 'Integral and fractional transversals under P7'.

Standard library only. Exits with status 1 on any failure.

1. For complete families C([n],k), decides P7 exactly: P7 fails iff there are
   seven k-subsets with no transversal of size <= 2, iff the absence sets
   A(v) = {i : v not in F_i} of the n points form a pairwise intersecting
   multiset of nonempty subsets of [7] in which every index occurs exactly
   n-k times. Exhaustive search over sorted multisets. For n < 2k every
   absence set has at least three indices (an absence set {i,j} would make
   F_i and F_j disjoint, and {i} would make F_i empty), and we may relabel
   the indices so that the first (largest) absence set is {0,...,p-1}.
2. Checks the equality family n = 7m+2, k = 4m+1 for m = 1, 2 and the
   threshold table, against bounds (F) and (F+) with t = n-k+1, z = n/k.
3. Exact rational checks of the algebra behind (F+) and the corollary.
4. Negative controls that must be rejected.
"""
import sys
from fractions import Fraction as Q

MASKS = list(range(1, 128))
POP = [bin(x).count("1") for x in range(128)]


def bad_seven_exists(n, k):
    """True iff seven k-subsets of [n] (repetition allowed) have no 2-transversal."""
    need = n - k
    if need <= 0:
        return False
    assert n < 2 * k
    order = sorted((x for x in MASKS if POP[x] >= 3), key=lambda x: (-POP[x], x))
    cnt = [0] * 7
    chosen = []

    def rec(start, left):
        if left == 0:
            return all(c == need for c in cnt)
        rem = sum(need - c for c in cnt)
        # every later set has between 3 and POP[order[start]] indices
        if start >= len(order) or not 3 * left <= rem <= POP[order[start]] * left:
            return False
        if any(need - c > left for c in cnt):
            return False
        for idx in range(start, len(order)):
            m = order[idx]
            if not chosen and m != (1 << POP[m]) - 1:
                continue  # symmetry: first set is {0,...,p-1}
            if any(cnt[i] >= need for i in range(7) if m >> i & 1):
                continue
            if any(not (m & o) for o in chosen):
                continue
            for i in range(7):
                if m >> i & 1:
                    cnt[i] += 1
            chosen.append(m)
            if rec(idx, left - 1):
                return True
            chosen.pop()
            for i in range(7):
                if m >> i & 1:
                    cnt[i] -= 1
        return False

    return rec(0, n)


def has_p7(n, k):
    return not bad_seven_exists(n, k)


def bound_F(k, z):
    return Q(k) * (4 * z - 1) / 8 + Q(9, 8)


def bound_Fplus(k, z):
    if z <= 2:
        return ((6 * k + 5) * (z - 1) + 3) / (4 * z - 1)
    return (3 * k * z + 8) / Q(7)


fails = []


def check(cond, msg):
    if not cond:
        fails.append(msg)


# 1-2. Complete families: thresholds and the equality family.
table = []
for k in range(3, 9):
    nmax = None
    for n in range(k + 1, 2 * k):
        if has_p7(n, k):
            nmax = n
        else:
            break
    table.append((k, nmax))
    # expected: ceil(7k/4)-1, plus one when k = 1 mod 4
    exp = -(-7 * k // 4) - 1 + (1 if k % 4 == 1 else 0)
    check(nmax == exp, f"threshold k={k}: got {nmax}, expected {exp}")
    for n in range(k + 1, nmax + 1):
        t, z = n - k + 1, Q(n, k)
        check(t <= bound_F(k, z), f"(F) fails on C({n},{k})")
        check(t <= bound_Fplus(k, z), f"(F+) fails on C({n},{k})")

for m in (1, 2):
    n, k = 7 * m + 2, 4 * m + 1
    check(has_p7(n, k), f"C({n},{k}) should have P7")
    t, z = n - k + 1, Q(n, k)
    check(t == bound_F(k, z), f"equality in (F) fails for m={m}")
    check(t == bound_Fplus(k, z), f"equality in (F+) fails for m={m}")

# Explicit witness that C(17,9) fails P7: absence sets are the Fano lines
# twice, two 5-sets and one 4-set; each index is absent exactly 8 times.
def is_bad(edges, n):
    for u in range(n):
        for v in range(u, n):
            if all(u in e or v in e for e in edges):
                return False
    return True


FANO = [{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}]
absences = FANO + FANO + [set(range(7)) - {0, 1}, set(range(7)) - {3, 5}, set(range(7)) - {2, 4, 6}]
edges17 = [{v for v in range(17) if i not in absences[v]} for i in range(7)]
check(all(len(e) == 9 for e in edges17), "witness edges must have size 9")
check(is_bad(edges17, 17), "C(17,9) witness must have no 2-transversal")

# 3. Algebra on a rational grid.
grid = 0
for k in range(1, 41):
    for B in range(0, 2 * k + 1):
        for num in range(0, 4 * k + 1):
            u = Q(num, 2 * k)  # u = z - 1 in [0, 2]
            z = 1 + u
            grid += 1
            t = B + 1
            # branch 1: d <= k - B/u and path bound give (F+) when z <= 2
            if 0 < u <= 1:
                d = k - Q(B) / u
                lhs_ok = (t <= Q(3, 4) * (k + d) + Q(5, 4))
                check(lhs_ok == (t <= bound_Fplus(k, z)),
                      f"branch-1 algebra k={k} B={B} u={u}")
            if u >= 1:
                d = k * u - B
                check((t <= Q(3, 4) * (k + d) + Q(5, 4)) == (t <= bound_Fplus(k, z)),
                      f"branch-2 algebra k={k} B={B} u={u}")
            # linear form: 3d/4 <= k*xi in the path bound gives (F)
            xi = u - Q(B, k)
            check((t <= Q(3, 4) * k + k * xi + Q(5, 4)) == (t <= bound_F(k, z)),
                  f"(F) algebra k={k} B={B} u={u}")
            # corollary: t >= (3/4+e)k and (F) imply z >= 7/4 + 2e - 9/(4k)
            if t <= bound_F(k, z):
                e = Q(t, k) - Q(3, 4)
                check(z >= Q(7, 4) + 2 * e - Q(9, 4 * k), f"corollary k={k} B={B} u={u}")

# 4. Negative controls.
controls = 0
if has_p7(7, 4):
    fails.append("control: C(7,4) (Fano complements) must fail P7")
controls += 1
if bad_seven_exists(9, 5):
    fails.append("control: search must not find a bad tuple in C(9,5)")
controls += 1
m = 2
n, k = 7 * m + 2, 4 * m + 1
if n - k + 1 <= bound_F(k, Q(n, k)) - Q(1, 100):
    fails.append("control: (F) with constant 9/8 - 1/100 must fail on C(16,9)")
controls += 1
if all(n - k + 1 <= Q(k) * (4 * Q(n, k) - 1) / 8 + Q(9, 8) - Q(1, 8) for n, k in [(9, 5), (16, 9)]):
    fails.append("control: constant 1 instead of 9/8 must fail")
controls += 1

if fails:
    print("FAILED:")
    for f in fails[:20]:
        print("  ", f)
    sys.exit(1)
print("Thresholds max n with P7 for C([n],k):", ", ".join(f"k={k}:{n}" for k, n in table))
print("Equality family C(9,5), C(16,9): P7 holds, C(17,9) fails, equality in (F) and (F+).")
print(f"Checked {grid} rational grid points for the algebra of (F), (F+) and the corollary.")
print(f"Confirmed {controls} negative controls.")
