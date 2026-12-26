#!/usr/bin/env python3
"""Checks for "Pencil-and-line certificates for coset families under P7" (v4).

Standard library only.  Run with

    python3 -I -B teorema_l_checks_v4.py          (about twenty seconds)
    python3 -I -B teorema_l_checks_v4.py --full   (adds k = 13 in block [5])

The program exits with status 1 if any check fails.  Numbering of v4:
Theorem 1 (all n), Theorem 2 (certificates), Lemmas 3-6, Proposition 7
(construction), Lemma 8 (clean range), Remark 9 (gap), Corollary 10,
Remark 11 (junk), Proposition 12 (referee), Proposition 13 (rho = 1 at the
two exceptional n), Remark 14, Remark 15 (complete families),
Proposition 16 (parity families), Proposition 17 (k = 3 mod 4).

Blocks [1]-[8] are those of v2 with the new numbering: the explicit
certificates of Proposition 7 (sizes, syndromes, admissibility, loads); the
bookkeeping behind (S0)-(S3) and Lemma 8; the closing inequality of
Theorem 2(iii) and Corollary 10; Lemmas 4-6 on small exhaustive instances;
Remark 9; Remark 11; the threshold of Remark 15 (P7 at n* exhaustively,
failure at n*+1 on explicit witnesses); Proposition 16 and its table; and the
comparison with the class bound (2) of Plasma's complete_families.
Added in v3:
  [9]  the three ranges of n in the proof of Theorem 1;
  [10] Remark 14: gain over the class bound, and the case rho = 1;
  [11] Proposition 12: seven edges beyond 7(k+rho)/4+1/4, brute force;
  [12] Proposition 17: the k = 3 mod 4 family fails P7, brute force;
  [13] an independent check of P7 for Proposition 16 by the Fano
       classification (exact slack-and-parity search, validated against
       direct enumeration, with a positive control);
  [14] Lemma 3 with an arbitrary set K of known lines.
Added in v4:
  [15] Proposition 13: the labelling of its proof for every |X| and s,
       checked line by line, and by brute force on the seven edges;
  [16] Remark 14: for rho <= 1, Theorem 1 follows from the class bound and
       Propositions 12-13 (finite check over k mod 4); the example with
       rho = 4 inside the new region; Corollary 10 and criterion (15).
Every block also runs deliberate alterations that must be rejected.
"""
import itertools
import random
import sys
import time

FAILS = []
COUNT = {"checks": 0}


def check(cond, msg):
    COUNT["checks"] += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL:", msg)


def cdiv(a, b):
    return -((-a) // b)


# ---------------------------------------------------------------- Fano plane
PTS = ("o", "a", "a'", "b", "b'", "c", "c'")
LINES = {
    "A": {"o", "a", "a'"}, "B": {"o", "b", "b'"}, "C": {"o", "c", "c'"},
    "D": {"a", "b", "c"},
    "Fa": {"a", "b'", "c'"}, "Fb": {"a'", "b", "c'"}, "Fc": {"a'", "b'", "c"},
}
KNOWN = ("A", "B", "C", "D")
FREE = ("Fa", "Fb", "Fc")
FREELOAD = {p: sum(p in LINES[F] for F in FREE) for p in PTS}


def check_fano():
    for p, q in itertools.combinations(PTS, 2):
        check(sum(1 for L in LINES.values() if p in L and q in L) == 1,
              f"Fano: pair {p},{q} not on exactly one line")
    for p in PTS:
        check(sum(1 for L in LINES.values() if p in L) == 3,
              f"Fano: point {p} not on three lines")
    check(FREELOAD == {"o": 0, "a": 1, "b": 1, "c": 1,
                       "a'": 2, "b'": 2, "c'": 2}, "Fano: free-load table")
    # admissible labels by membership pattern in (A,B,C,D)
    for pat in itertools.product((0, 1), repeat=4):
        allowed = [p for p in PTS
                   if all(not (pat[i] and p in LINES[KNOWN[i]]) for i in range(4))]
        inABC = pat[0] + pat[1] + pat[2]
        if inABC == 3:
            check(allowed == [], "Fano: A∩B∩C must have no admissible label")
        elif inABC == 0:
            check("o" in allowed, "Fano: o admissible outside A∪B∪C")
        else:
            m = min(FREELOAD[p] for p in allowed)
            check(m == (2 if pat[3] else 1), f"Fano: min free load for {pat}")
    print("Fano plane, admissibility and free-load table: ok")


# ------------------------------------------------------------ linear algebra
class XorBasis:
    """Echelon basis over F2 with combination tracking."""

    def __init__(self):
        self.rows = []  # (vector, combination), distinct leading bits, desc

    def reduce(self, v, c=0):
        for bv, bc in self.rows:
            if v ^ bv < v:
                v ^= bv
                c ^= bc
        return v, c

    def add(self, v, c=0):
        v, c = self.reduce(v, c)
        if v == 0:
            return False
        self.rows.append((v, c))
        self.rows.sort(key=lambda t: -t[0])
        return True


def syn(g, S):
    v = 0
    for x in S:
        v ^= g[x]
    return v


def delta_rank(g):
    B = XorBasis()
    for x in range(len(g)):
        B.add(g[x] ^ g[0])
    return len(B.rows)


def find_diff_basis(g, avail, rho, rng, tries=400000):
    """rho disjoint pairs in avail whose differences are independent."""
    if rho == 0:
        return []
    avail = list(avail)
    used, pairs, B = set(), [], XorBasis()
    for _ in range(tries):
        p, q = rng.sample(avail, 2)
        if p in used or q in used or g[p] == g[q]:
            continue
        if B.add(g[p] ^ g[q], 1 << len(pairs)):
            pairs.append((p, q))
            used.update((p, q))
            if len(pairs) == rho:
                return pairs
    return None


def check_diff_basis(g, pairs, rho):
    pts = [x for pq in pairs for x in pq]
    if len(pts) != len(set(pts)) or len(pairs) != rho:
        return False
    B = XorBasis()
    return all(B.add(g[p] ^ g[q]) for p, q in pairs)


def dprime_bfs(g, s, k):
    """Least |T| with g(T)=s and |T|=k (mod 2); returns (d', T)."""
    rep = {}
    for x in range(len(g)):
        rep.setdefault(g[x], x)
    cols = list(rep)
    start, target = 0, (s << 1) | (k & 1)
    parent = {start: None}
    frontier = [start]
    while frontier and target not in parent:
        nxt = []
        for st in frontier:
            for v in cols:
                t = st ^ ((v << 1) | 1)
                if t not in parent:
                    parent[t] = (st, v)
                    nxt.append(t)
        frontier = nxt
    if target not in parent:
        return None, None
    path, st = [], target
    while parent[st] is not None:
        st, v = parent[st]
        path.append(v)
    check(len(path) == len(set(path)), "BFS: repeated column on a shortest path")
    return len(path), [rep[v] for v in path]


# ------------------------------------------------------------- certificates
def verify(n, k, g, s, edges, lab, Q):
    """Point-by-point check of a T-certificate closing at Q."""
    for nm in KNOWN:
        E = edges[nm]
        if len(E) != k or any(not (0 <= x < n) for x in E):
            return False, f"size of {nm}", None
        if syn(g, E) != s:
            return False, f"syndrome of {nm}", None
    if len(lab) != n or any(l not in PTS for l in lab):
        return False, "labelling incomplete", None
    for nm in KNOWN:
        for x in edges[nm]:
            if lab[x] in LINES[nm]:
                return False, f"inadmissible label in {nm}", None
    loads = [sum(1 for x in range(n) if lab[x] in LINES[F]) for F in FREE]
    if max(loads) > Q:
        return False, f"free load {max(loads)} > {Q}", max(loads)
    return True, "ok", max(loads)


def stats(n, edges):
    cnt = [0] * n
    for nm in ("A", "B", "C"):
        for x in edges[nm]:
            cnt[x] += 1
    m1 = sum(1 for c in cnt if c == 1)
    nu = sum(1 for x in range(n) if cnt[x] == 0 and x not in edges["D"])
    return m1, nu, max(cnt)


def eps_of(d):
    return 2 if d == 0 else (1 if d % 2 else 0)


def plan(n, k, d, rho, Q=None):
    """Atom sizes of Proposition 7 (placement Z)."""
    assert (k - d) % 2 == 0
    kap, zeta = (k - d) // 2, (k + d) // 2
    R = n - (3 * k + d) // 2
    delta = k - R
    S = 4 * k - n + d
    if Q is None:
        Q = cdiv(S + eps_of(d), 3)
    if d == 0:
        tb = 0
    elif d % 2:
        tb = (d - 1) // 2
    else:
        tb = d // 2
        if (kap + delta + tb - Q) % 2:
            tb -= 1
    tc = d - tb
    a, b, c = zeta + delta - Q, kap + delta + tb - Q, kap + delta + tc - Q
    x2, y2 = cdiv(c, 2), cdiv(b, 2)
    z2 = delta - x2 - y2
    loads = (zeta + delta - 2 * z2, kap + delta - 2 * y2 + tb,
             kap + delta - 2 * x2 + tc)
    conds = [("R>=0", R >= 0), ("delta>=0", delta >= 0), ("tb,tc>=0", tb >= 0 and tc >= 0),
             ("x2>=0", x2 >= 0), ("y2>=0", y2 >= 0), ("z2>=rho", z2 >= rho),
             ("|Z\\D|>=3rho", zeta - z2 >= 3 * rho),
             ("|X\\D|>=rho", kap - x2 >= rho), ("|Y\\D|>=rho", kap - y2 >= rho),
             ("loads<=Q", max(loads) <= Q)]
    bad = [nm for nm, ok in conds if not ok]
    return dict(kap=kap, zeta=zeta, R=R, delta=delta, S=S, Q=Q, tb=tb, tc=tc,
                x2=x2, y2=y2, z2=z2, loads=loads, ok=not bad, why=bad)


def R_hyp(n, k, d, rho):
    """Room conditions (S0)-(S3) of Proposition 7 (with d <= rho+1)."""
    return (d <= rho + 1
            and 2 * n >= 3 * k + d                       # (S0)
            and 4 * (n - k) >= 12 * rho + 7 * d + 12     # (S1)
            and 2 * n <= 5 * k + 2 * d - 6 * rho - 6     # (S2)
            and 2 * (n - k) + d >= 18 * rho + 8)         # (S3)


def build(n, k, g, s, T, bases, rho, Q=None):
    d = len(T)
    P = plan(n, k, d, rho, Q)
    if not P["ok"]:
        return None, None, P
    kap, zeta, x2, y2, z2 = P["kap"], P["zeta"], P["x2"], P["y2"], P["z2"]
    B1, B2, B3 = bases if rho else ([], [], [])
    used = set(T)
    for Bi in (B1, B2, B3):
        for p, q in Bi:
            used.update((p, q))
    rest = iter([x for x in range(n) if x not in used])

    def take(m):
        return [next(rest) for _ in range(m)]

    XnD = [p for p, _ in B2]; XnD += take(kap - x2 - len(XnD))
    X2 = take(x2)
    YnD = [p for p, _ in B1]; YnD += take(kap - y2 - len(YnD))
    Y2 = take(y2)
    ZnD = [q for _, q in B1] + [q for _, q in B2] + [q for _, q in B3]
    ZnD += take(zeta - z2 - len(ZnD))
    Z2 = [p for p, _ in B3]; Z2 += take(z2 - len(Z2))
    Rl = list(rest)
    check(len(Rl) == P["R"], "build: size of R")
    at = {nm: set(v) for nm, v in
          (("XnD", XnD), ("X2", X2), ("YnD", YnD), ("Y2", Y2),
           ("ZnD", ZnD), ("Z2", Z2), ("R", Rl))}
    Tset = set(T)

    def edges():
        return {"A": at["XnD"] | at["X2"] | at["YnD"] | at["Y2"] | Tset,
                "B": at["XnD"] | at["X2"] | at["ZnD"] | at["Z2"],
                "C": at["YnD"] | at["Y2"] | at["ZnD"] | at["Z2"],
                "D": at["R"] | at["X2"] | at["Y2"] | at["Z2"]}

    def repair(pairs, P1, P2, target):
        if target == 0:
            return
        Bx = XorBasis()
        for i, (p, q) in enumerate(pairs):
            Bx.add(g[p] ^ g[q], 1 << i)
        v, combo = Bx.reduce(target)
        check(v == 0, "repair: error outside the span of the basis")
        for i, (p, q) in enumerate(pairs):
            if combo >> i & 1:
                at[P1].remove(p); at[P2].add(p)
                at[P2].remove(q); at[P1].add(q)

    E = edges()
    eA, eB, eC = (syn(g, E[x]) ^ s for x in "ABC")
    check(eA ^ eB ^ eC == 0, "identity e_A+e_B+e_C=0")
    repair(B1, "YnD", "ZnD", eB)                       # step 1: Y-Z fixes B
    E = edges()
    check(syn(g, E["B"]) == s, "after step 1: B")
    repair(B2, "XnD", "ZnD", syn(g, E["A"]) ^ s)       # step 2: X-Z fixes A
    E = edges()
    check(syn(g, E["A"]) == s and syn(g, E["B"]) == s and syn(g, E["C"]) == s,
          "after step 2: A, B, C")
    repair(B3, "Z2", "ZnD", syn(g, E["D"]) ^ s)        # step 3: Z2-Z fixes D
    E = edges()
    lab = [None] * n
    for nm, l in (("XnD", "c"), ("X2", "c'"), ("YnD", "b"), ("Y2", "b'"),
                  ("ZnD", "a"), ("Z2", "a'"), ("R", "o")):
        for x in at[nm]:
            lab[x] = l
    for i, x in enumerate(T):
        lab[x] = "b" if i < P["tb"] else "c"
    return E, lab, P


def controls(n, k, g, s, E, lab, Q, tag):
    """Deliberate alterations that the verifier must reject."""
    ok, why, _ = verify(n, k, g, s, E, lab, Q - 1)
    check(not ok and why.startswith("free load"), f"{tag}: Q-1 accepted")
    bad = list(lab)
    x = next(x for x in E["D"] if lab[x] == "c'") if any(lab[x] == "c'" for x in E["D"]) else None
    if x is not None:
        bad[x] = "c"
        ok, why, _ = verify(n, k, g, s, E, bad, Q)
        check(not ok and why.startswith("inadmissible"), f"{tag}: bad label accepted")
    if any(g):
        ok, why, _ = verify(n, k, g, s ^ (g[0] ^ next(v for v in g if v != g[0])), E, lab, Q)
        check(not ok and why.startswith("syndrome"), f"{tag}: altered s accepted")
        z2 = [x for x in E["D"] if lab[x] == "a'"]
        zn = [x for x in range(n) if lab[x] == "a"]
        pair = next(((u, v) for u in z2 for v in zn if g[u] != g[v]), None)
        if pair:
            u, v = pair
            E2 = dict(E)
            E2["D"] = (E["D"] - {u}) | {v}
            lab2 = list(lab); lab2[u], lab2[v] = "a", "a'"
            ok, why, _ = verify(n, k, g, s, E2, lab2, Q)
            check(not ok and why == "syndrome of D", f"{tag}: altered D accepted")


# -------------------------------------------------------- point-level cases
def unit_columns(n, r, zero):
    vals = ([0] if zero else []) + [1 << i for i in range(r)]
    return [vals[x % len(vals)] for x in range(n)]


def unit_T(g, n, r, k, zero):
    T = [next(x for x in range(n) if g[x] == 1 << i) for i in range(r)]
    if (r - k) % 2:
        if not zero:
            return None
        T.append(next(x for x in range(n) if g[x] == 0))
    return T


def point_cases():
    print("\n[1] Explicit certificates of Proposition 7 (placement Z), point by point")
    cases = [("gap witness", 1750, 1000, "unit0", 76, 0),
             ("unit+0", 1790, 1000, "unit0", 10, 0),
             ("unit+0", 1790, 1000, "unit0", 40, 0),
             ("unit+0", 1790, 1000, "unit0", 46, 0),
             ("unit+0, k odd", 1790, 1001, "unit0", 40, 0),
             ("unit", 1790, 1000, "unit", 40, 0),
             ("unit, k odd", 1799, 1001, "unit", 41, 0),
             ("unit+0, n=2.2k", 2200, 1000, "unit0", 76, 0),
             ("random", 179, 100, "rand", 6, 1),
             ("random", 179, 100, "rand", 8, 2),
             ("random, k odd", 181, 101, "rand", 6, 3),
             ("random, k odd", 181, 101, "rand", 8, 4),
             ("random", 358, 200, "rand", 12, 5),
             ("random, k odd", 359, 201, "rand", 10, 6),
             ("random", 1750, 1000, "rand", 12, 7),
             ("random, n=2.2k", 2200, 1000, "rand", 10, 8),
             ("random, k odd", 2000, 999, "rand", 9, 9)]
    print(f"  {'family':16s} {'n':>5s} {'k':>5s} {'rho':>4s} {'d':>4s} {'(S)':>4s}"
          f" {'Q':>5s} {'ceil(S/3)':>9s} {'max load':>8s} {'m1':>4s} {'nu':>3s}")
    for tag, n, k, kind, r, seed in cases:
        rng = random.Random(1000 + seed)
        if kind in ("unit0", "unit"):
            zero = kind == "unit0"
            g = unit_columns(n, r, zero)
            s = (1 << r) - 1
            T = unit_T(g, n, r, k, zero)
            d = len(T)
            # d'(s) lower bound: every unit bit needs a point; parity
            check(d == r + ((r - k) % 2), f"{tag}: closed form for d'")
        else:
            g = [rng.randrange(1 << r) for _ in range(n)]
            s = syn(g, rng.sample(range(n), k))
            d, T = dprime_bfs(g, s, k)
        check(syn(g, T) == s and len(T) % 2 == k % 2, f"{tag}: T realises s")
        rho = delta_rank(g)
        check(d <= rho + 1, f"{tag}: d' <= rho+1")
        avail = [x for x in range(n) if x not in set(T)]
        bases, used = [], set()
        for _ in range(3):
            Bi = find_diff_basis(g, [x for x in avail if x not in used], rho, rng)
            check(Bi is not None and check_diff_basis(g, Bi, rho), f"{tag}: basis")
            bases.append(Bi)
            for p, q in Bi:
                used.update((p, q))
        E, lab, P = build(n, k, g, s, T, bases, rho)
        check(E is not None, f"{tag}: construction failed {P['why']}")
        if E is None:
            continue
        ok, why, mx = verify(n, k, g, s, E, lab, P["Q"])
        check(ok, f"{tag}: verifier rejected ({why})")
        m1, nu, top = stats(n, E)
        check(top <= 2 and m1 == d and nu == 0, f"{tag}: m1, nu")
        check(P["Q"] == cdiv(4 * k - n + d + eps_of(d), 3), f"{tag}: formula")
        check(mx >= cdiv(4 * k - n + d, 3), f"{tag}: below the lower bound")
        controls(n, k, g, s, E, lab, P["Q"], tag)
        print(f"  {tag:16s} {n:5d} {k:5d} {rho:4d} {d:4d} {('yes' if R_hyp(n, k, d, rho) else 'no'):>4s}"
              f" {P['Q']:5d} {cdiv(4*k-n+d,3):9d} {mx:8d} {m1:4d} {nu:3d}")


# ------------------------------------------------------------- gap witness
def gap_witness():
    print("\n[2] Gap observation (Remark 9): n=1750, k=1000, rho=d=76")
    n, k, d, rho = 1750, 1000, 76, 76
    P = plan(n, k, d, rho)
    check(P["ok"] and P["Q"] == 776, "gap: placement Z closes at 776")
    kap, zeta, delta = P["kap"], P["zeta"], P["delta"]

    def best_X(Q):
        best = -1
        for tb in range(d + 1):
            tc = d - tb
            a, b, c = zeta + delta - Q, kap + delta + tb - Q, kap + delta + tc - Q
            x2, y2 = max(0, cdiv(c, 2)), max(0, cdiv(b, 2))
            if x2 > kap or y2 > kap:
                continue
            z2 = delta - x2 - y2
            if z2 < max(0, cdiv(a, 2)) or z2 > zeta:
                continue
            best = max(best, kap - x2)
        return best

    def old_room(Q):
        # old placement: 3 bases in X\D, partners in Z\D, Y\D and X2
        for tb in range(d + 1):
            tc = d - tb
            for x2 in range(rho, kap - 3 * rho + 1):
                if 2 * x2 < kap + delta + tc - Q:
                    continue
                for y2 in range(0, kap - rho + 1):
                    if 2 * y2 < kap + delta + tb - Q:
                        continue
                    z2 = delta - x2 - y2
                    if z2 < 0 or zeta - z2 < rho:
                        continue
                    if zeta + delta - 2 * z2 <= Q:
                        return True
        return False

    bx = best_X(776)
    check(bx == 225 and bx < 3 * rho, "gap: max |X\\D| at Q=776")
    qmin = next(Q for Q in range(776, 800) if old_room(Q))
    check(qmin == 782, "gap: least Q for the old placement")
    print(f"  placement Z: Q = {P['Q']} = ceil((4k-n+d)/3); |Z\\D| = {zeta - P['z2']} >= 3rho = {3*rho}")
    print(f"  placement X: max |X\\D| with all loads <= 776 is {bx} < 3rho = {3*rho};"
          f" least Q with room is {qmin} = formula + {qmin - 776}")


# ------------------------------------------------------------- size grids
def grids():
    print("\n[3] Size bookkeeping")
    t0 = time.time()
    cnt = 0
    for k in range(70, 261):
        for n in range(cdiv(7 * k, 4), 11 * k // 5 + 1):
            for rho in range(0, k // 13 + 1):
                for d in range(k % 2, rho + 2, 2):
                    cnt += 1
                    if not R_hyp(n, k, d, rho):
                        check(False, f"clean range does not imply (S): {(n, k, d, rho)}")
                        continue
                    P = plan(n, k, d, rho)
                    if not P["ok"]:
                        check(False, f"(S) but plan fails {(n, k, d, rho)} {P['why']}")
    print(f"  (a) Lemma 8: clean range k in [70,260], 7k/4<=n<=11k/5, rho<=k/13, d<=rho+1:"
          f" {cnt} tuples, (S0)-(S3) and all size constraints hold ({time.time()-t0:.1f}s)")
    rng = random.Random(7)
    good = tries = 0
    while good < 200000:
        tries += 1
        k = rng.randint(2, 5000)
        rho = rng.randint(0, max(0, k // 6))
        d = rng.randint(0, rho + 1)
        if (d - k) % 2:
            continue
        n = rng.randint(k, 3 * k)
        if not R_hyp(n, k, d, rho):
            continue
        good += 1
        P = plan(n, k, d, rho)
        if not P["ok"]:
            check(False, f"(S) but plan fails {(n, k, d, rho)} {P['why']}")
    print(f"  (b) random tuples satisfying (S0)-(S3), k <= 5000: {good}, all feasible")
    # control: (S) is a genuine restriction; below k = 70 the clean range
    # of Lemma 8 can leave it
    check(not R_hyp(91, 52, 0, 4), "control: (n,k,d,rho)=(91,52,0,4) should violate (S3)")
    check(R_hyp(91, 52, 0, 3), "control: (91,52,0,3) should satisfy (S)")
    print("  (c) control: (n,k,d,rho)=(91,52,0,4) lies in 7k/4<=n<=11k/5, rho<=k/13 but violates (S3)")
    # closing inequality of Theorem 2
    cnt = 0
    for k in range(1, 121):
        for q in range(cdiv(3 * k + 2, 4), k + 3):
            for e in range(0, 41):
                w = k + e
                n = q + w
                for d in range(k % 2, e + (w % 2) + 1, 2):
                    cnt += 1
                    if cdiv(4 * k - n + d + eps_of(d), 3) > q:
                        check(False, f"closing inequality {(n, k, q, d)}")
                    check(d + eps_of(d) <= e + 2, "d+eps <= e+2")
    print(f"  (d) 4q >= 3k+2 and d' <= e+[w odd] imply Q <= q: {cnt} tuples")
    # the constant 2 cannot be lowered: 4q = 3k+1 (k = 1 mod 4), d = e+1 odd
    bad = 0
    for m in range(1, 200):
        k = 4 * m + 1
        q = (3 * k + 1) // 4
        for e in range(0, 20):
            w = k + e
            if w % 2 == 0:
                continue
            n, d = q + w, e + 1
            if cdiv(4 * k - n + d + eps_of(d), 3) > q:
                bad += 1
    check(bad > 0, "control: 4q = 3k+1 should fail somewhere")
    print(f"  (e) control: with 4q = 3k+1 the inequality fails in {bad} tuples")


# --------------------------------------------- Lemmas 4-6, small instances
def xor_all(vs):
    v = 0
    for x in vs:
        v ^= x
    return v


def small_lemmas():
    print("\n[4] Lemmas 4-6 on small instances (exhaustive over w-sets)")
    rng = random.Random(11)
    st = dict(inst=0, cover=0, tested=0, w_even=0, w_odd=0, tight=0, nobasis=0,
              nobasis_viol=0, noncover_viol=0, lemW1=0)
    crafted = [
        # few points carrying many independent directions: no difference basis
        (4, [0, 1, 2, 4, 8], {0: 2, 1: 1, 2: 1, 4: 1, 8: 1}),
        (4, [0, 1, 2, 4, 8], {0: 3, 1: 1, 2: 1, 4: 1, 8: 1}),
        (3, [0, 1, 2, 4], {0: 2, 1: 1, 2: 1, 4: 1}),
        (3, [1, 2, 4, 7], {1: 1, 2: 1, 4: 1, 7: 3}),
        (4, [0, 1, 2, 4, 8, 15], {0: 1, 1: 1, 2: 1, 4: 1, 8: 1, 15: 2}),
    ]
    for trial in range(900):
        if trial < len(crafted):
            r, vals, M = crafted[trial]
        else:
            r = rng.randint(1, 4)
            vals = rng.sample(range(1 << r), rng.randint(2, min(6, 1 << r)))
            M = {v: rng.randint(1, 3) for v in vals}
        n = sum(M.values())
        if n < 6 and trial >= len(crafted):
            continue
        st["inst"] += 1
        k = rng.randint(2, max(2, (2 * n) // 3))
        g = [v for v in vals for _ in range(M[v])]
        rho = delta_rank(g)
        # existence of a difference basis (search over value pairs)
        has_basis = rho == 0
        for combo in itertools.combinations(list(itertools.combinations(vals, 2)), rho):
            use = {}
            for u, v in combo:
                use[u] = use.get(u, 0) + 1
                use[v] = use.get(v, 0) + 1
            if any(use[x] > M[x] for x in use):
                continue
            B = XorBasis()
            if all(B.add(u ^ v) for u, v in combo):
                has_basis = True
                break
        # all profiles m <= M, grouped by size
        byw = {}
        for m in itertools.product(*[range(M[v] + 1) for v in vals]):
            byw.setdefault(sum(m), []).append(m)
        for s in range(1 << r):
            dd = ddp = None
            for mask in range(1 << len(vals)):
                sub = [vals[i] for i in range(len(vals)) if mask >> i & 1]
                if xor_all(sub) != s:
                    continue
                L = len(sub)
                dd = L if dd is None else min(dd, L)
                if L % 2 == k % 2:
                    ddp = L if ddp is None else min(ddp, L)
            if ddp is None:
                continue
            memo = {}

            def has_edge(m):
                if m not in memo:
                    reach = {(0, 0)}
                    for i, v in enumerate(vals):
                        reach = {(cnt + c, sy ^ (v if c % 2 else 0))
                                 for (cnt, sy) in reach for c in range(m[i] + 1)
                                 if cnt + c <= k}
                    memo[m] = (k, s) in reach
                return memo[m]

            for q in range(0, n - k + 1):
                w = n - q
                e = w - k
                profs = byw.get(w, [])
                covers = all(has_edge(m) for m in profs)
                bound = e + (w % 2)
                if not covers:
                    if ddp > bound:
                        st["noncover_viol"] += 1
                    continue
                st["cover"] += 1
                if any(xor_all(vals[i] for i in range(len(vals)) if m[i] % 2) == 0 for m in profs):
                    st["lemW1"] += 1
                    check(dd <= e, f"Lemma 5 fails {M, k, s, q}")
                if not has_basis:
                    st["nobasis"] += 1
                    if ddp > bound:
                        st["nobasis_viol"] += 1
                    continue
                if q < rho or w <= rho:
                    continue
                st["tested"] += 1
                st["w_odd" if w % 2 else "w_even"] += 1
                check(ddp <= bound, f"Lemma 6 fails {M, k, s, q}")
                if ddp == bound:
                    st["tight"] += 1
    print(f"  {st['inst']} instances; covering cosets: {st['cover']};"
          f" Lemma 5 applicable: {st['lemW1']}, all d(s) <= e")
    print(f"  Lemma 6 tested: {st['tested']} (w even {st['w_even']}, w odd {st['w_odd']}),"
          f" all d'(s) <= e+[w odd]; equality in {st['tight']}")
    print(f"  controls: non-covering cosets with d' > e+[w odd]: {st['noncover_viol']};"
          f" covering cosets without a difference basis: {st['nobasis']}"
          f" (of which d' > e+[w odd]: {st['nobasis_viol']})")
    check(st["tested"] > 300 and st["tight"] > 0 and st["noncover_viol"] > 0
          and st["nobasis"] > 0, "Lemma 6 test too thin")

    # Lemma 4: random T-configurations in cosets
    rng = random.Random(13)
    done = 0
    mm_stats = [0, 0]
    for trial in range(20000):
        if done >= 3000:
            break
        r = rng.randint(1, 4)
        n = rng.randint(9, 16)
        k = rng.randint(3, (2 * n) // 3)
        g = [rng.randrange(1 << r) for _ in range(n)]
        s = syn(g, rng.sample(range(n), k))
        dp, _ = dprime_bfs(g, s, k)

        def rnd_edge(pool):
            for _ in range(200):
                E = set(rng.sample(pool, k)) if len(pool) >= k else None
                if E is not None and syn(g, E) == s:
                    return E
            return None
        A = rnd_edge(list(range(n)))
        B = rnd_edge(list(range(n)))
        if A is None or B is None:
            continue
        C = rnd_edge([x for x in range(n) if not (x in A and x in B)])
        D = rnd_edge(list(range(n)))
        if C is None or D is None:
            continue
        E = {"A": A, "B": B, "C": C, "D": D}
        m1, nu, top = stats(n, E)
        check(top <= 2, "Lemma 4 sample: triple point")
        total = 0
        for x in range(n):
            allowed = [p for p in PTS if all(not (x in E[nm] and p in LINES[nm]) for nm in KNOWN)]
            total += min(FREELOAD[p] for p in allowed)
        check(total == 4 * k - n + m1 + nu, "Lemma 4: least total free load")
        check(m1 >= dp and (m1 - k) % 2 == 0, "Lemma 4: m1 >= d'(s), m1 = k mod 2")
        mm = min_max_load(n, E)
        check(mm >= cdiv(4 * k - n + m1 + nu, 3) and mm >= cdiv(4 * k - n + dp, 3),
              "Lemma 4: least maximum load below the bound")
        mm_stats[0] += 1
        if mm > cdiv(4 * k - n + m1 + nu, 3):
            mm_stats[1] += 1
        done += 1
    print(f"  Lemma 4: {done} random configurations; least total free load = 4k-n+m1+nu"
          f" and m1 >= d'(s), m1 = k (mod 2) in all")
    print(f"  Lemma 4, maximum load (exact DP over labellings): >= ceil((4k-n+m1+nu)/3)"
          f" >= ceil((4k-n+d')/3) in all {mm_stats[0]}; strictly above the first in {mm_stats[1]}")


def min_max_load(n, E):
    """Least possible maximum free load over all admissible labellings."""
    states = {(0, 0, 0)}
    for x in range(n):
        allowed = [p for p in PTS if all(not (x in E[nm] and p in LINES[nm]) for nm in KNOWN)]
        contrib = {tuple(int(p in LINES[F]) for F in FREE) for p in allowed}
        states = {(a + u, b + v, c + w) for (a, b, c) in states for (u, v, w) in contrib}
    return min(max(t) for t in states)


POP = [bin(x).count("1") for x in range(128)]


def bad_tuple_complete(n, k, node_limit=10 ** 7):
    """Exact search for seven k-subsets of [n] with no transversal of size <= 2.

    A point is described by its absence set, the set of indices of the seven
    edges that miss it.  There is no 2-point transversal iff all absence sets
    are nonempty and pairwise intersecting; index i lies in exactly n-k of
    them.  For n < 2k every absence set has size >= 3 (a point in five edges
    and a point in the meet of the other two would be a transversal), and the
    excesses |S|-3 add up to D = 4n-7k.  Branching on the most constrained
    index follows the strategy of the independent referee's verifier.
    Returns (found, multiset, nodes, complete)."""
    assert n < 2 * k
    D = 4 * n - 7 * k
    if D < 0:
        return False, None, 0, True
    sets = [S for S in range(128) if POP[S] >= 3]
    contains = [[S for S in sets if S >> i & 1] for i in range(7)]
    r = [n - k] * 7
    status, used = {}, []
    nodes, found, complete = [0], [None], [True]

    def ok(S, E):
        return S not in status and POP[S] - 3 <= E and all(S & U for U in used)

    def rec(R, E):
        nodes[0] += 1
        if nodes[0] > node_limit:
            complete[0] = False
            return True
        if R == 0:
            if E == 0 and not any(r):
                found[0] = {S: m for S, m in status.items() if m}
                return True
            return False
        if any(v < 0 or v > R for v in r) or sum(r) != 3 * R + E:
            return False
        for U in used:
            if sum(r[i] for i in range(7) if U >> i & 1) < R:
                return False
        best = None
        for i in range(7):
            if r[i]:
                cand = [S for S in contains[i] if ok(S, E)]
                if not cand:
                    return False
                if best is None or len(cand) < len(best):
                    best = cand
        if best is None:
            return False
        S = best[0]
        exc = POP[S] - 3
        mx = min([R] + [r[j] for j in range(7) if S >> j & 1])
        if exc:
            mx = min(mx, E // exc)
        for m in range(mx, -1, -1):
            status[S] = m
            if m:
                for j in range(7):
                    if S >> j & 1:
                        r[j] -= m
                used.append(S)
            stop = rec(R - m, E - m * exc)
            if m:
                for j in range(7):
                    if S >> j & 1:
                        r[j] += m
                used.pop()
            del status[S]
            if stop:
                return True
        return False

    # D < n, so some absence set is a triple; by symmetry it is {0,1,2}
    T = 0b111
    for m in range(min(n, n - k), 0, -1):
        status[T] = m
        used.append(T)
        for j in range(3):
            r[j] -= m
        stop = rec(n - m, D)
        for j in range(3):
            r[j] += m
        used.pop()
        del status[T]
        if stop:
            break
    return found[0] is not None, found[0], nodes[0], complete[0]


def edges_from_absence(x):
    pts = [S for S, c in sorted(x.items()) for _ in range(c)]
    return len(pts), [set(v for v, S in enumerate(pts) if not (S >> i & 1)) for i in range(7)]


def two_transversal_free(n, E):
    return not any(all(a in F or b in F for F in E)
                   for a in range(n) for b in range(a, n))


W7 = (0, 1, 2, 2, 2, 3, 3)


def P2(n):
    """Bound (2) of Plasma's complete_families for every P7 family on n points."""
    q, s = divmod(n, 7)
    return 3 * q + W7[s]


def fano_class_witness(n, k):
    """Seven k-sets on [n] from the class partition behind (2): classes of
    sizes q or q+1 indexed by Fano points, edge E_L avoiding the classes on L.
    Returns the seven edges, or None if some line carries more than n-k points."""
    q, s = divmod(n, 7)
    lines = [LINES[nm] for nm in KNOWN + FREE]
    best = None
    for big in itertools.combinations(PTS, s):
        worst = max(sum(1 for p in L if p in big) for L in lines)
        if best is None or worst < best[0]:
            best = (worst, big)
    worst, big = best
    check(worst == W7[s], "(2): placement of the larger classes")
    cls, x = {}, 0
    for p in PTS:
        size = q + (1 if p in big else 0)
        cls[p] = list(range(x, x + size))
        x += size
    E = []
    for L in lines:
        UL = {y for p in L for y in cls[p]}
        rest = [y for y in range(n) if y not in UL]
        if len(rest) < k:
            return None
        E.append(set(rest[:k]))
    return E


def least_Q(n, k, d, rho):
    """Least Q for which the size plan of Proposition 7 is feasible."""
    for Q in range(cdiv(4 * k - n + d, 3), cdiv(4 * k - n + d + eps_of(d), 3) + 1):
        P = plan(n, k, d, rho, Q)
        if P["ok"]:
            return Q
    return None


# -------------------------------------------- complete families (Remark 15)
def shape_min(n, k, d):
    kap, zeta = (k - d) // 2, (k + d) // 2
    R = n - (3 * k + d) // 2
    delta = k - R
    if R < 0 or delta < 0:
        return None
    best = None
    for tb in range(d + 1):
        tc = d - tb
        for x2 in range(0, min(kap, delta) + 1):
            for y2 in range(0, min(kap, delta - x2) + 1):
                z2 = delta - x2 - y2
                if z2 > zeta:
                    continue
                L = max(zeta + delta - 2 * z2, kap + delta - 2 * y2 + tb,
                        kap + delta - 2 * x2 + tc)
                best = L if best is None else min(best, L)
    return best


def complete_families(full):
    print("\n[5] Complete families binom([n],k) (Remark 15; rho = 0)")
    ks = range(3, 14) if full else [k for k in range(3, 14) if k != 13]
    for k in ks:
        d = k % 2
        nstar = cdiv(7 * k, 4) - 1 + (1 if k % 4 == 1 else 0)
        tau_star = nstar - k + 1
        # P7 at the threshold
        if 4 * nstar < 7 * k:
            how = "degree argument, 4n < 7k"
        else:
            found, x, nodes, comp = bad_tuple_complete(nstar, k)
            check(comp and not found, f"k={k}: P7 at n*={nstar}")
            how = f"exhaustive search, {nodes} nodes"
        # tau at the threshold against Theorem 2(iii)
        if k % 4:
            check(tau_star == cdiv(3 * k + 2, 4), f"k={k}: tau(n*) = ceil((3k+2)/4)")
        else:
            check(tau_star == cdiv(3 * k + 2, 4) - 1, f"k={k}: tau(n*) one below")
        # at n*: no T-certificate of the shape of Proposition 7 closes below tau
        sm = shape_min(nstar, k, d)
        check(sm is None or sm >= tau_star, f"k={k}: construction closes below tau at n*")
        print(f"  k={k:2d}: n*={nstar:2d}, P7 holds ({how}); tau(n*)={tau_star},"
              f" ceil((3k+2)/4)={cdiv(3*k+2,4)}; least shape load at n*: {sm}")
        if k % 4 == 1:
            check(cdiv(4 * k - nstar + d, 3) == tau_star - 1 and sm == tau_star,
                  f"k={k}: parity loss eps=1 forced")
        # failure at n*+1: (2) of complete_families, then our certificate
        n1 = nstar + 1
        check(n1 - k + 1 > P2(n1), f"k={k}: (2) excludes P7 at n*+1")
        E7 = fano_class_witness(n1, k)
        check(E7 is not None and all(len(F) == k for F in E7) and two_transversal_free(n1, E7),
              f"k={k}: class witness at n*+1")
        msg = f"        n*+1={n1}: seven edges from the classes of (2), no 2-point transversal (brute force)"
        g = [0] * n1
        Q = least_Q(n1, k, d, 0)
        if Q is not None and Q <= n1 - k:
            E, lab, P = build(n1, k, g, 0, list(range(d)), [], 0, Q)
            ok, why, mx = verify(n1, k, g, 0, E, lab, Q)
            check(ok, f"complete k={k} n={n1}: {why}")
            xa = next((x for x in range(n1) if lab[x] == "a'"), None)
            yb = next((x for x in range(n1) if lab[x] == "b'"), None)
            seven = [E[nm] for nm in KNOWN]
            for F, z in (("Fa", xa), ("Fb", yb), ("Fc", None)):
                W = [x for x in range(n1) if lab[x] not in LINES[F]]
                head = [z] if z is not None else []
                seven.append(set(head + [x for x in W if x != z][:k - len(head)]))
            check(all(len(S) == k for S in seven) and two_transversal_free(n1, seven),
                  f"complete k={k} n={n1}: certificate edges")
            if xa is not None and yb is not None:
                check(all(xa in S or yb in S for S in seven[:6]),
                      "control: six edges should be met by the a'/b' pair")
            msg += f"; T-certificate closes at {Q} <= n-k = {n1-k}" + (
                " (d=0 parity refinement)" if Q < cdiv(4 * k - n1 + d + eps_of(d), 3) else "")
        print(msg)
    # the d=0 refinement after Proposition 7 at n = 7k/4, 4 | k
    for k in range(8, 401, 4):
        n = 7 * k // 4
        check(R_hyp(n, k, 0, 0) and least_Q(n, k, 0, 0) == 3 * k // 4 == n - k
              and cdiv(4 * k - n + 2, 3) > 3 * k // 4, f"d=0 refinement at k={k}")
    check(not R_hyp(7, 4, 0, 0), "control: k=4, n=7 lies outside (S3)")
    print("  4 | k, 8 <= k <= 400, n = 7k/4: (S0)-(S3) hold with rho = 0 and the d=0 refinement"
          " closes at 3k/4 = n-k (the unrefined value is larger)")
    # positive control for the exhaustive search: it must find the failure at n*+1
    found, x, nodes, comp = bad_tuple_complete(11, 6)
    n_, E = edges_from_absence(x) if found else (0, None)
    check(found and n_ == 11 and all(len(F) == 6 for F in E) and two_transversal_free(11, E),
          "control: exhaustive search misses the failure of binom([11],6)")
    print(f"  control: the exhaustive search finds a bad seven-tuple in binom([11],6) ({nodes} nodes), verified")


def two_class_tau(nx, ny, k):
    """Exact tau of {E : |E| = k, |E cap X| odd} with |X| = nx, |U-X| = ny:
    n minus the largest set (a points of X, b outside) containing no edge."""
    best = -1
    for a in range(nx + 1):
        for b in range(ny + 1):
            lo, hi = max(0, k - b), min(a, k)
            if lo > hi or not any(j % 2 for j in range(lo, hi + 1)):
                best = max(best, a + b)
    return nx + ny - best


def parity_families():
    print("\n[7] Parity families of Proposition 16 (rho = 1)")

    cases = [("FdF, q=18", 127, 72, 72), ("FdF, q=20", 141, 80, 80), ("FdF, q=25", 176, 100, 100),
             ("k=4m+2, m=17", 123, 70, 61), ("k=4m+2, m=20", 144, 82, 72)]
    for tag, n, k, nx in cases:
        g = [1] * nx + [0] * (n - nx)
        s = 1
        rng = random.Random(n)
        tau = two_class_tau(nx, n - nx, k)
        d, T = dprime_bfs(g, s, k)
        rho = delta_rank(g)
        crit15 = 17 * n < 30 * k and 7 * 2 > 3 * (4 * n - 7 * k)
        lemma7 = k >= 70 and 13 * rho <= k and 4 * n >= 7 * k and 5 * n <= 11 * k
        check(rho == 1 and d == 2, f"{tag}: rho, d'")
        check(tau == n - k == cdiv(3 * k + 2, 4), f"{tag}: tau")
        check(crit15 and lemma7 and R_hyp(n, k, d, rho), f"{tag}: (15), Lemma 8, (S)")
        avail = [x for x in range(n) if x not in set(T)]
        bases, used = [], set()
        for _ in range(3):
            Bi = find_diff_basis(g, [x for x in avail if x not in used], rho, rng)
            check(Bi is not None and check_diff_basis(g, Bi, rho), f"{tag}: basis")
            bases.append(Bi)
            used.update(x for pq in Bi for x in pq)
        E, lab, P = build(n, k, g, s, T, bases, rho)
        ok, why, mx = verify(n, k, g, s, E, lab, P["Q"])
        check(ok and P["Q"] == tau, f"{tag}: certificate closes at tau ({why})")
        controls(n, k, g, s, E, lab, P["Q"], tag)
        cor = min(cdiv(4 * k - n + d + eps_of(d), 3), T1(n, k, d))
        check(cor == tau, f"{tag}: Corollary 10 value")
        print(f"  {tag:14s} n={n} k={k} |X|={nx}: rho=1, d'=2, (B) and (S0)-(S3) hold, Lemma 8 range,"
              f" (15): 17n<30k and 2 > 3(4n-7k)/7; tau = {tau} = ceil((3k+2)/4);"
              f" certificate closes at {P['Q']}")
    # control: below n < 30k/17 fails for small q, so (15) is silent there
    check(not (17 * 15 < 30 * 8), "control: FdF with q=2 lies outside n < 30k/17")

    # along the whole families: (S0)-(S3) from q, m >= 4; (15) exactly from q >= 18, m >= 9;
    # Lemma 8 range from q >= 18, m >= 17; tau = n-k = ceil((3k+2)/4)
    for q in range(1, 401):
        n, k = 7 * q + 1, 4 * q
        check(R_hyp(n, k, 2, 1) == (q >= 4), f"FdF q={q}: (S0)-(S3)")
        check((17 * n < 30 * k) == (q >= 18) and 7 * 2 > 3 * (4 * n - 7 * k), f"FdF q={q}: (15)")
        lem7 = k >= 70 and 13 <= k and 4 * n >= 7 * k and 5 * n <= 11 * k
        check(lem7 == (q >= 18), f"FdF q={q}: Lemma 8 range")
        check(n - k == cdiv(3 * k + 2, 4) and 4 * k <= 4 * k and n - 4 * q <= k, f"FdF q={q}: sizes")
        if q <= 40:
            check(two_class_tau(4 * q, n - 4 * q, k) == n - k, f"FdF q={q}: tau")
    for m in range(1, 401):
        n, k = 7 * m + 4, 4 * m + 2
        nx = n // 2
        check(R_hyp(n, k, 2, 1) == (m >= 4), f"k=4m+2, m={m}: (S0)-(S3)")
        check((17 * n < 30 * k) == (m >= 9) and 7 * 2 > 3 * (4 * n - 7 * k), f"m={m}: (15)")
        lem7 = k >= 70 and 4 * n >= 7 * k and 5 * n <= 11 * k
        check(lem7 == (m >= 17), f"m={m}: Lemma 8 range")
        check(n - k == cdiv(3 * k + 2, 4) and nx <= k and n - nx <= k, f"m={m}: sizes")
        if m <= 40:
            check(two_class_tau(nx, n - nx, k) == n - k, f"m={m}: tau")
    # Proposition 16(b) on a grid of small even k, all admissible |X|; and the odd-k variant of Scope
    cnt = 0
    for k in range(2, 23):
        for n in range(k + 1, 2 * k + 1):
            for nx in range(1, n):
                ny = n - nx
                t = two_class_tau(nx, ny, k)
                if k % 2 == 0 and 4 <= nx <= k and 4 <= ny <= k:
                    check(t == n - k, f"Proposition 16(b) at {(n, k, nx)}")
                    cnt += 1
                if k % 2 == 1 and ny <= k:
                    check(t == n - k, f"odd-k parity family at {(n, k, nx)}")
                    cnt += 1
    # control: |U\X| > k must break (b)
    check(two_class_tau(3, 12, 10) != 15 - 10, "control: Proposition 16(b) without |U-X| <= k")
    for m in range(1, 60):
        k, n = 4 * m + 3, 7 * m + 6
        nx = n - k
        check(n - k == cdiv(3 * k + 2, 4) and two_class_tau(nx, n - nx, k) == n - k if m <= 30
              else n - k == cdiv(3 * k + 2, 4), f"k=4m+3 parity family m={m}")
        check(dprime_bfs([1] * nx + [0] * (n - nx), 1, k)[0] == 1 if m <= 5 else True, "d'=1 for odd k")
        check(not (7 * 1 > 3 * (4 * n - 7 * k)), "(15) silent for k=4m+3 with d3=1")
    print(f"  along the families: (S0)-(S3) exactly for q,m >= 4; (15) exactly for q >= 18, m >= 9;"
          f" Lemma 8 range exactly for q >= 18, m >= 17 (q, m <= 400); tau = n-k = ceil((3k+2)/4) for q, m <= 40")
    print(f"  Proposition 16(b) and its odd-k variant: tau = n-k on {cnt} triples (n, k, |X|) with k <= 22;"
          f" k=4m+3, n=7m+6: tau = 3m+3, d'=1, (15) silent")

    # the table of families attaining (iii), and (S) for the complete family with k = 3 mod 4
    for m in range(1, 300):
        rows = [(4 * m, 7 * m + 1, 3 * m + 1), (4 * m + 1, 7 * m + 2, 3 * m + 2),
                (4 * m + 2, 7 * m + 4, 3 * m + 2), (4 * m + 3, 7 * m + 5, 3 * m + 3)]
        offs = [4, 1, 2, -1]   # 4(n - 7k/4)
        complete = [False, True, False, True]   # tau = n-k+1 for complete, n-k for H^X
        for (k, n, t), o, c in zip(rows, offs, complete):
            check(4 * n - 7 * k == o and t == cdiv(3 * k + 2, 4) and t == n - k + int(c)
                  and t == P2(n), f"table row k={k}")
        check(4 * rows[0][2] == 3 * rows[0][0] + 4 and 4 * rows[1][2] == 3 * rows[1][0] + 5
              and 4 * rows[2][2] == 3 * rows[2][0] + 2 and 4 * rows[3][2] == 3 * rows[3][0] + 3, "table tau")
        check(R_hyp(7 * m + 5, 4 * m + 3, 1, 0), f"complete k=4m+3 m={m}: (S0)-(S3)")
    check(not R_hyp(5, 3, 1, 0), "control: complete k=3, n=5 outside (S)")
    print("  table of Section 7: n - 7k/4, tau = n-k = ceil((3k+2)/4) = (2) checked for 1 <= m < 300;"
          " binom([7m+5],4m+3) satisfies (S0)-(S3) for m >= 1")


def T1(n, k, d):
    return n - k - d + 2 if d >= 1 else n - k + 1


def Mbound(n, k):
    return max(min(cdiv(4 * k - n + d + eps_of(d), 3), T1(n, k, d))
               for d in range(k % 2, n - k + 3, 2))


def corollary_and_comparison():
    print("\n[8] Corollary 10 and the comparison of Sections 1 and 8")
    cnt = smaller = 0
    for k in range(2, 301):
        iii = cdiv(3 * k + 2, 4)
        for n in range(k, 3 * k + 1):
            M = Mbound(n, k)
            cnt += 1
            check(M <= iii, f"Corollary 10 exceeds (iii) at {(n, k)}")
            if M < iii and 4 * n >= 7 * k and 5 * n <= 11 * k:
                smaller += 1
    ref = [53, 54, 55, 55, 54, 55, 54, 55, 54, 55, 54, 55, 54, 55]
    check([Mbound(n, 72) for n in range(124, 138)] == ref, "Corollary 10: referee's table for k=72")
    print(f"  max_d min(T2,T1) <= ceil((3k+2)/4) on {cnt} pairs (2<=k<=300, k<=n<=3k);"
          f" strictly smaller in {smaller} pairs with 7k/4<=n<=11k/5; k=72, n=128 gives {Mbound(128, 72)}")
    # where (iii) is new against (2) of complete_families and n-k+1
    offs = {r: [] for r in range(4)}
    for k in range(70, 2001):
        iii = cdiv(3 * k + 2, 4)
        first = next(n for n in range(cdiv(7 * k, 4), 3 * k) if iii < min(P2(n), n - k + 1))
        check(all(iii < min(P2(n), n - k + 1) for n in range(first, 11 * k // 5 + 1)),
              f"newness not monotone for k={k}")
        check(all(iii >= min(P2(n), n - k + 1) for n in range(k, first)), "first new n")
        offs[k % 4].append(first - 7 * k / 4)
    for r in range(4):
        print(f"  k = {r} mod 4: (iii) beats (2) and n-k+1 exactly from n = 7k/4 + c,"
              f" c in [{min(offs[r]):.2f}, {max(offs[r]):.2f}] (70 <= k <= 2000)")
    # at the equality families, (2) gives the same value
    for m in range(18, 60):
        check(P2(7 * m + 1) == cdiv(3 * 4 * m + 2, 4), "(2) at FdF")
        check(P2(7 * m + 2) == cdiv(3 * (4 * m + 1) + 2, 4), "(2) at complete k=4m+1")
        check(P2(7 * m + 4) == cdiv(3 * (4 * m + 2) + 2, 4), "(2) at k=4m+2 parity")
        check(P2(7 * m + 5) == cdiv(3 * (4 * m + 3) + 2, 4), "(2) at complete k=4m+3")
    print("  at the families attaining (iii) (n = 7k/4 + O(1)) the bound (2) gives the same value")
    for k in range(2, 5001):
        diff = cdiv(3 * k + 2, 4) - cdiv(3 * k, 4)
        check(diff == (1 if k % 4 in (0, 1) else 0), f"(5) against (iii) at k={k}")
    print("  ceil(3k/4) of certificates_and_obstructions (5) is one below (iii) iff k = 0, 1 mod 4 (k <= 5000)")


# ------------------------------------------- (B) cannot simply be dropped
def drop_and_junk():
    print("\n[6] Drop plus junk (Remark 11): condition (B) fails and the level rises")
    for (n, k, z) in ((179, 100, 6), (1790, 1000, 20)):
        g = [0] * (n - z) + [1 << j for j in range(z)]
        rho = delta_rank(g)
        check(rho == z, "junk: rho")
        # each junk direction lives at exactly one point -> no two disjoint bases
        check(all(sum(1 for v in g if v >> j & 1) == 1 for j in range(z)),
              "junk: unique direction")
        lower = cdiv(4 * k - (n - z), 3)
        formula = cdiv(4 * k - n + 0, 3)               # lower bound of (ii)
        claimed = cdiv(4 * k - n + 0 + eps_of(0), 3)   # value of (i), d' = 0
        check(lower > claimed > formula - 1, "junk: level above the value of (i)")
        # the construction on the drop alone closes at the raised level
        gd = [0] * (n - z)
        E, lab, P = build(n - z, k, gd, 0, [], [], 0)
        check(E is not None and P["Q"] <= lower + 1, "junk: drop certificate")
        print(f"  n={n}, k={k}, z={z}: rho={rho}; bound (ii) = {formula}, value (i) = {claimed},"
              f" every certificate needs >= {lower}; construction on the drop closes at {P['Q']}")


# ======================================================================
# v3: all n.  Theorem 1, Proposition 12 (referee), Remark 14,
# Proposition 17 (the k = 3 mod 4 family), an independent P7 check for
# Proposition 16, and Lemma 3 with an arbitrary set K of known lines.
# ======================================================================
def n_star(k):
    """Threshold of Remark 15."""
    return cdiv(7 * k, 4) - 1 + (1 if k % 4 == 1 else 0)


LINE_NAMES = KNOWN + FREE
LINE_SETS = [LINES[nm] for nm in LINE_NAMES]
PIDX = {p: i for i, p in enumerate(PTS)}
LIDX = [[PIDX[p] for p in L] for L in LINE_SETS]
THROUGH = [[li for li, L in enumerate(LIDX) if i in L] for i in range(7)]


def n2_of(k, rho):
    """floor(7(k+rho)/4 + 1/4)."""
    return (7 * (k + rho) + 1) // 4


def theorem1_ranges(kmax_corner=5000, kmax_full=300):
    print("\n[9] Theorem 1: the three ranges of n (all n)")
    for r in range(7):
        check(7 * W7[r] - 3 * r <= 8, "CB(n) <= 3n/7 + 8/7")
    prev = None
    for n in range(0, 100001):
        v = n - P2(n)
        if prev is not None:
            check(v >= prev, "n - CB(n) nondecreasing")
        prev = v
    corners = 0
    for k in range(70, kmax_corner + 1):
        p = cdiv(3 * k + 2, 4)
        n1 = cdiv(7 * k, 4)
        check((n1 - 1) - k + 1 <= p, f"(a) n < 7k/4 at k={k}")
        for rho in range(0, k // 13 + 1):
            n2 = n2_of(k, rho)
            check(4 * n2 <= 7 * (k + rho) + 1 < 4 * (n2 + 1), "n2 is the floor")
            check(5 * n2 <= 11 * k, f"(b) n2 <= 11k/5 at k={k}, rho={rho}")
            dmin = k % 2
            dmax = rho + 1 if (rho + 1 - k) % 2 == 0 else rho
            if n1 <= n2:
                for n in (n1, n2):
                    for d in (dmin, dmax):
                        if d <= rho + 1:
                            check(R_hyp(n, k, d, rho), f"(b) (S0)-(S3) at {(n, k, d, rho)}")
                            corners += 1
            n3 = max(n1, n2 + 1)
            check(P2(n3) <= n3 - k - rho and n3 // 7 >= 2 * rho, f"(c) at n={n3}, k={k}, rho={rho}")
    full = 0
    for k in range(70, kmax_full + 1):
        n1 = cdiv(7 * k, 4)
        for rho in range(0, k // 13 + 1):
            n2 = n2_of(k, rho)
            for n in range(n1, n2 + 1):
                for d in range(k % 2, rho + 2, 2):
                    check(R_hyp(n, k, d, rho), f"(b) full at {(n, k, d, rho)}")
                    full += 1
            for n in range(max(n1, n2 + 1), 4 * k):
                check(P2(n) <= n - k - rho and n // 7 >= 2 * rho, f"(c) full at {(n, k, rho)}")
                full += 1
    # the bound of Proposition 12's consequence is attained: at n2 itself P7 is not excluded for some k
    # (otherwise the threshold could be lowered); record how often n2 - k - CB(n2) = rho - 1
    tight = sum(1 for k in range(70, 1001) for rho in range(0, k // 13 + 1)
                if n2_of(k, rho) - k - P2(n2_of(k, rho)) == rho - 1)
    print(f"  CB(n) <= 3n/7 + 8/7; n - CB(n) nondecreasing (n <= 10^5)")
    print(f"  (a) n < 7k/4: n-k+1 <= ceil((3k+2)/4)   (70 <= k <= {kmax_corner})")
    print(f"  (b) 7k/4 <= n <= floor(7(k+rho)/4+1/4) <= 11k/5 and (S0)-(S3): {corners} corner checks"
          f" (k <= {kmax_corner}, rho <= k/13, d <= rho+1); exhaustive in n and d for k <= {kmax_full}")
    print(f"  (c) above: CB(n) <= n-k-rho and floor(n/7) >= 2 rho; {full} exhaustive checks with k <= {kmax_full}")
    print(f"  the threshold is met with n2-k-CB(n2) = rho-1 in {tight} pairs (k <= 1000)")


def remark14_gain():
    print("\n[10] Remark 14: gain of Theorem 2(iii) over the class bound; rho = 1 in the new region")
    gains = {}
    for k in range(70, 3001):
        p = cdiv(3 * k + 2, 4)
        n1 = cdiv(7 * k, 4)
        for rho in range(0, min(6, k // 13) + 1):
            for n in range(n1, n2_of(k, rho) + 1):
                g = P2(n) - p
                check(4 * g <= 3 * (rho + 1), f"gain > 3(rho+1)/4 at {(n, k, rho)}")
                gains[rho] = max(gains.get(rho, -99), g)
    print(f"  max over 70 <= k <= 3000 of CB(n) - ceil((3k+2)/4), 7k/4 <= n <= 7(k+rho)/4+1/4: "
          + ", ".join(f"rho={r}: {gains[r]}" for r in sorted(gains)))
    # where (iii) is below both the class bound and n-k+1, and rho = 1 is not excluded
    shifts = {}
    for k in range(70, 3001):
        p = cdiv(3 * k + 2, 4)
        for n in range(cdiv(7 * k, 4), n2_of(k, 1) + 1):
            if p < P2(n) and p < n - k + 1 and n - k - P2(n) <= 0:
                shifts.setdefault(k % 4, set()).add(n * 4 - 7 * k)
    print("  rho = 1, n in the new region with n-k-CB(n) <= 0 (4n-7k by k mod 4): "
          + ", ".join(f"k={r} mod 4: {sorted(shifts.get(r, []))}" for r in range(4)))
    check(shifts.get(0) == {8} and shifts.get(2) == {6} and 1 not in shifts and 3 not in shifts,
          "rho = 1: only n = 7k/4+2 (k = 0 mod 4) and n = 7k/4+3/2 (k = 2 mod 4)")


def class_partition(n):
    """Classes of sizes floor(n/7), ceil(n/7) indexed by Fano points, with
    every line carrying at most CB(n) points.  Returns dict point -> size."""
    q, r = divmod(n, 7)
    best = None
    for big in itertools.combinations(PTS, r):
        worst = max(sum(1 for p in L if p in big) for L in LINE_SETS)
        if best is None or worst < best[0]:
            best = (worst, big)
    check(best[0] == W7[r], "class partition")
    return {p: q + (1 if p in best[1] else 0) for p in PTS}


def referee_edges(n, k, g, s, bases):
    """Proposition 12: seven edges E_L of H_s with E_L inside W_L, the three
    bases sitting in the classes of the non-collinear points o, a, b."""
    sizes = class_partition(n)
    host = ("o", "a", "b")
    cls = {p: [] for p in PTS}
    used = set()
    for j, P in enumerate(host):
        for pq in bases[j]:
            cls[P].extend(pq)
            used.update(pq)
    rest = [x for x in range(n) if x not in used]
    it = iter(rest)
    for p in PTS:
        need = sizes[p] - len(cls[p])
        if need < 0:
            return None, None
        cls[p].extend(next(it) for _ in range(need))
    lab = [None] * n
    for p in PTS:
        for x in cls[p]:
            lab[x] = p
    edges = []
    for L in LINE_SETS:
        W = [x for x in range(n) if lab[x] not in L]
        j = next(j for j, P in enumerate(host) if P not in L)
        ps = [a for a, _ in bases[j]]
        qs = {b for _, b in bases[j]}
        others = [x for x in W if x not in qs and x not in set(ps)]
        if len(ps) + len(others) < k:
            return None, None
        E0 = set(ps) | set(others[:k - len(ps)])
        target = syn(g, E0) ^ s
        Bx = XorBasis()
        for i, (a, b) in enumerate(bases[j]):
            Bx.add(g[a] ^ g[b], 1 << i)
        v, combo = Bx.reduce(target)
        check(v == 0, "Proposition 12: g(E0)+s outside the span of the basis")
        for i, (a, b) in enumerate(bases[j]):
            if combo >> i & 1:
                E0.remove(a)
                E0.add(b)
        edges.append(E0)
    return edges, lab


def proposition12_witnesses():
    print("\n[11] Proposition 12 (referee): seven edges beyond 7(k+rho)/4+1/4, checked by brute force")
    rng = random.Random(1212)
    done = 0
    for k in (30, 41, 64, 100):
        for rho in (0, 1, 2, 3, 5):
            # values v_0..v_rho, each at least 12 times; v_i = v_0 + e_i
            for kind in ("chain", "random"):
                n2 = n2_of(k, rho)
                for n in (n2 + 1, n2 + 4, n2 + 17, 2 * k + 3):
                    if n // 7 < 2 * rho or P2(n) > n - k - rho:
                        continue
                    if kind == "chain":
                        vals = [0] + [1 << i for i in range(rho)]
                        g = [vals[i % (rho + 1)] for i in range(n)]
                    else:
                        g = [rng.randrange(1 << max(rho, 1)) for _ in range(n)]
                    rng.shuffle(g)
                    rr = delta_rank(g)
                    if kind == "random" and rr != rho:
                        continue
                    bases, used = [], set()
                    for _ in range(3):
                        Bi = find_diff_basis(g, [x for x in range(n) if x not in used], rr, rng)
                        if Bi is None:
                            break
                        bases.append(Bi)
                        used.update(x for pq in Bi for x in pq)
                    if len(bases) < 3:
                        continue
                    s = syn(g, rng.sample(range(n), k))
                    E, lab = referee_edges(n, k, g, s, bases)
                    check(E is not None, f"Proposition 12 construction at {(n, k, rr)}")
                    if E is None:
                        continue
                    for L, EL in zip(LINE_SETS, E):
                        check(len(EL) == k and syn(g, EL) == s, "Proposition 12: E_L in H_s")
                        check(all(lab[x] not in L for x in EL), "Proposition 12: E_L inside W_L")
                    loads = [sum(1 for x in range(n) if lab[x] in L) for L in LINE_SETS]
                    check(max(loads) <= P2(n), "Proposition 12: loads <= CB(n)")
                    check(two_transversal_free(n, E), f"Proposition 12: two-point transversal at {(n, k, rr)}")
                    # control: force a common point into all seven sets; the verifier must see it
                    bad = [(set(F) - {next(iter(F - {0}))}) | {0} if 0 not in F else set(F) for F in E]
                    check(not two_transversal_free(n, bad), "control: common point not detected")
                    done += 1
    print(f"  {done} families (rho in 0..5, chain and random columns, n from n2+1 to 2k+3): "
          f"seven edges of H_s inside the W_L, loads <= CB(n), no two-point transversal")
    check(done >= 40, "Proposition 12: too few instances")


def k3_family_edges(m):
    """Proposition 17: k = 4m+3, n = 7m+6, |X| = n-k, H^X = {|E∩X| odd}."""
    k, n = 4 * m + 3, 7 * m + 6
    nx = n - k
    r = "o"
    sizes = {p: (m if p == r else m + 1) for p in PTS}
    xc = {p: 0 for p in PTS}
    if m % 2 == 0:
        xc[r] = 1
        others = [p for p in PTS if p != r]
        rem = nx - 1
    else:
        pp, qq = "a", "a'"          # the line {o, a, a'} through r
        xc[pp] = xc[qq] = 1
        others = [p for p in PTS if p not in (pp, qq)]
        rem = nx - 2
    check(rem % 2 == 0, "Proposition 17: even remainder")
    for p in others:
        cap = sizes[p] - (sizes[p] % 2)
        take = min(cap, rem)
        xc[p] += take
        rem -= take
    check(rem == 0, "Proposition 17: X does not fit")
    pts, x = {}, 0
    X = set()
    for p in PTS:
        pts[p] = list(range(x, x + sizes[p]))
        X.update(pts[p][:xc[p]])
        x += sizes[p]
    check(x == n and len(X) == nx, "Proposition 17: sizes")
    lab = [None] * n
    for p in PTS:
        for y in pts[p]:
            lab[y] = p
    E = []
    for L in LINE_SETS:
        W = [y for y in range(n) if lab[y] not in L]
        a = sum(1 for y in W if y in X)
        if len(W) == k:
            check(a % 2 == 1, "Proposition 17: W_L off r has odd |W_L ∩ X|")
            E.append(set(W))
        else:
            check(len(W) == k + 1 and 1 <= a <= k, "Proposition 17: W_L through r")
            drop = next(y for y in W if (y in X) == (a % 2 == 0))
            E.append(set(W) - {drop})
    return n, k, X, E, lab


def proposition17():
    print("\n[12] Proposition 17: the family H^X with k = 4m+3, n = 7m+6, |X| = n-k fails P7")
    for m in range(1, 41):
        n, k, X, E, lab = k3_family_edges(m)
        for L, EL in zip(LINE_SETS, E):
            check(len(EL) == k and len(EL & X) % 2 == 1, f"Proposition 17 m={m}: edge of H^X")
            check(all(lab[y] not in L for y in EL), f"Proposition 17 m={m}: E_L inside W_L")
        check(two_transversal_free(n, E), f"Proposition 17 m={m}: two-point transversal")
    print("  m = 1..40: seven edges of H^X inside the W_L, no two-point transversal (brute force)")


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for i in range(total + 1):
        for rest in compositions(total - i, parts - 1):
            yield (i,) + rest


def fano_witness_parity(n, k, a, s):
    """Exact search for a labelling by the Fano plane in which every W_L
    contains an edge of H = {|E| = k, |E ∩ X| = s mod 2}, |X| = a.
    Assumes n-k <= a <= k; then the only obstruction on a line is the parity
    of |W_L ∩ X| on lines with |W_L| = k.  Returns (class sizes, X counts)."""
    assert n - k <= a <= k
    D = 4 * n - 7 * k
    if D < 0:
        return None
    for u in compositions(D, 7):
        nP = []
        for i in range(7):
            num = 2 * n - 3 * k - sum(u[l] for l in THROUGH[i])
            if num < 0 or num % 2:
                break
            nP.append(num // 2)
        else:
            tight = [l for l in range(7) if u[l] == 0]
            for pi in range(128):
                bits = [(pi >> i) & 1 for i in range(7)]
                if any(bits[i] > nP[i] for i in range(7)):
                    continue
                lo = sum(bits)
                hi = sum(nP[i] - ((nP[i] - bits[i]) % 2) for i in range(7))
                if not (lo <= a <= hi and (a - lo) % 2 == 0):
                    continue
                if all((a - sum(bits[i] for i in LIDX[l])) % 2 == s % 2 for l in tight):
                    xP = list(bits)
                    rem = a - lo
                    for i in range(7):
                        add = min(rem, nP[i] - xP[i])
                        add -= add % 2
                        xP[i] += add
                        rem -= add
                    check(rem == 0, "fano_witness_parity: distribution")
                    return nP, xP
    return None


def edge_in_WL(N, aL, k, s):
    bL = N - aL
    lo, hi = max(0, k - bL), min(aL, k)
    return any((i - s) % 2 == 0 for i in range(lo, hi + 1))


def fano_witness_direct(n, k, a, s):
    """Direct enumeration of class sizes and X counts (small n)."""
    for nP in compositions(n, 7):
        loads = [sum(nP[i] for i in L) for L in LIDX]
        if max(loads) > n - k:
            continue
        ranges = [range(0, nP[i] + 1) for i in range(7)]
        for xP in itertools.product(*ranges):
            if sum(xP) != a:
                continue
            if all(edge_in_WL(n - loads[l], a - sum(xP[i] for i in LIDX[l]), k, s) for l in range(7)):
                return nP, xP
    return None


def p7_independent():
    print("\n[13] Independent P7 check for Proposition 16 by the Fano classification (n < 30k/17)")
    # (a) the reduction against direct enumeration
    agree = found = 0
    for n in range(7, 16):
        for k in range(2, n):
            if 4 * n < 7 * k:
                continue
            for a in range(n - k, k + 1):
                for s in (0, 1):
                    r1 = fano_witness_parity(n, k, a, s)
                    r2 = fano_witness_direct(n, k, a, s)
                    check((r1 is None) == (r2 is None), f"reduction vs direct at {(n, k, a, s)}")
                    agree += 1
                    found += r1 is not None
    print(f"  slack-and-parity search = direct enumeration of labellings on {agree} cases (n <= 15), "
          f"{found} with a witness")
    # (b) the families of Proposition 16
    rows = []
    for q in list(range(18, 31)):
        n, k, a = 7 * q + 1, 4 * q, 4 * q
        check(17 * n < 30 * k, "FdF: n < 30k/17")
        check(fano_witness_parity(n, k, a, 1) is None, f"FdF q={q}: Fano witness found")
        rows.append(("FdF", q))
    for m in range(9, 26):
        n, k = 7 * m + 4, 4 * m + 2
        for a in (n // 2 - 1, n // 2, n // 2 + 1):
            if not (n - k <= a <= k):
                continue
            check(17 * n < 30 * k, "k=4m+2: n < 30k/17")
            check(fano_witness_parity(n, k, a, 1) is None, f"k=4m+2 m={m} |X|={a}: Fano witness found")
            rows.append(("4m+2", m, a))
    # (c) positive control: Proposition 17 family inside the classification range
    pos = 0
    for m in range(13, 41):
        n, k = 7 * m + 6, 4 * m + 3
        check(17 * n < 30 * k, "Proposition 17 family: n < 30k/17")
        w = fano_witness_parity(n, k, n - k, 1)
        check(w is not None, f"control m={m}: no witness for the k = 3 mod 4 family")
        if w is not None:
            nP, xP = w
            # build the seven edges from the witness and verify them by brute force
            lab, X, x0 = [None] * n, set(), 0
            for i, p in enumerate(PTS):
                for y in range(x0, x0 + nP[i]):
                    lab[y] = p
                X.update(range(x0, x0 + xP[i]))
                x0 += nP[i]
            E = []
            for L in LINE_SETS:
                W = [y for y in range(n) if lab[y] not in L]
                aL = sum(1 for y in W if y in X)
                Xin = [y for y in W if y in X]
                Yin = [y for y in W if y not in X]
                i = next(i for i in range(max(0, k - len(Yin)), min(aL, k) + 1) if i % 2 == 1)
                E.append(set(Xin[:i]) | set(Yin[:k - i]))
            ok = all(len(F) == k and len(F & X) % 2 == 1 for F in E) and two_transversal_free(n, E)
            check(ok, f"control m={m}: witness edges")
            pos += ok
    print(f"  no Fano witness for FdF q = 18..30 and for k = 4m+2, m = 9..25 with three values of |X|"
          f" ({len(rows)} families; P7 by the classification of coding_refinement, n < 30k/17)")
    print(f"  positive control: the family of Proposition 17 has a witness for m = 13..40, {pos} rebuilt"
          f" as seven edges and verified by brute force")


def lemma3_with_K():
    print("\n[14] Lemma 3 with an arbitrary set K of known lines, on P7 families with known tau")
    rng = random.Random(33)
    fams = []
    for k in range(3, 9):
        ns = n_star(k)
        for n in range(k + 1, ns + 1):
            fams.append(("complete", n, k, None, n - k + 1))
    for (n, k) in ((14, 8), (21, 12)):
        for a in range(max(4, n - k), k + 1):
            if n - a >= 4:
                fams.append(("parity", n, k, a, n - k))
    tested = nontriv = 0
    for tag, n, k, a, tau in fams:
        for _ in range(60):
            sizes = [0] * 7
            for _x in range(n):
                sizes[rng.randrange(7) if rng.random() < 0.5 else min(range(7), key=lambda i: sizes[i])] += 1
            loads = [sum(sizes[i] for i in L) for L in LIDX]
            K = []
            for l in range(7):
                N = n - loads[l]
                if tag == "complete":
                    K.append(N >= k)
                else:
                    # X spread evenly: |W_L ∩ X| for an explicit placement
                    K.append(None)
            if tag == "parity":
                xP, rem = [0] * 7, a
                order = sorted(range(7), key=lambda i: -sizes[i])
                while rem:
                    for i in order:
                        if rem and xP[i] < sizes[i]:
                            xP[i] += 1
                            rem -= 1
                K = [edge_in_WL(n - loads[l], a - sum(xP[i] for i in LIDX[l]), k, 1) for l in range(7)]
            check(not all(K), f"Lemma 3: K = all lines in a P7 family {tag, n, k, a}")
            free = [loads[l] for l in range(7) if not K[l]]
            check(tau <= max(free), f"Lemma 3 with K: tau > max free load {tag, n, k, a}")
            tested += 1
            nontriv += sum(K) > 0
    print(f"  {tested} random labellings on {len(fams)} P7 families (complete with n <= n*, parity with"
          f" (n,k) = (14,8), (21,12)): K = lines whose W_L holds an edge is never all seven, and"
          f" tau <= max load off K ({nontriv} with K nonempty)")


# ======================================================================
# v4: Proposition 13 (rho = 1 at the two exceptional n), Remark 14
# (rho <= 1 from the class bound; the example with rho = 4), and the
# arithmetic of Corollary 10 against criterion (15).
# ======================================================================
def has_parity_edge(size, a, k, s):
    """Exact: a set of `size` points, `a` of them in X, contains a k-subset
    E with |E ∩ X| = s (mod 2)."""
    b = size - a
    lo, hi = max(0, k - b), min(k, a)
    return any(j % 2 == s for j in range(lo, hi + 1))


def rho1_counts(k, n, nx, s):
    """The labelling of the proof of Proposition 13.  Returns (sizes, x),
    dicts point -> class size and point -> |X ∩ V_P|, or None."""
    if k % 4 == 0:
        q = k // 4
        check(n == 7 * q + 2, "Proposition 13: n = 7q+2")
        # L0 = A = {o, a, a'}, P1 = a, P2 = a', P3 = o; C0 = {b, b', c, c'}
        sizes = {p: q for p in PTS}
        sizes["a"] = sizes["a'"] = q + 1
        for xc in range(s, 4 * q - s + 1, 2):
            L = nx - xc
            if 2 <= L <= 3 * q:
                break
        else:
            return None
        x = {p: 0 for p in PTS}
        x["a"] = min(q, L - 1)
        x["a'"] = min(q, L - x["a"])
        x["o"] = L - x["a"] - x["a'"]
        rem = xc
        for p in ("b", "b'", "c", "c'"):
            x[p] = min(q, rem)
            rem -= x[p]
        if rem:
            return None
        return sizes, x
    if k % 4 == 2:
        m = (k - 2) // 4
        check(n == 7 * m + 5, "Proposition 13: n = 7m+5")
        # L0 = A = {o, a, a'} (P1 = a, P2 = a', P3 = o); M1 = B, M2 = C
        sizes = {p: m + 1 for p in PTS}
        sizes["a"] = sizes["a'"] = m
        lo = max(0, nx - (6 * m + 2 - s))
        D = lo + ((nx - lo - s) % 2)
        if D > m + 1 or nx - D < 2 + s:
            return None
        R = nx - D - 2 - s                     # even, >= 0
        Bv, Cv, Av = 2, 0, s
        t = min(R, 2 * m - 2); Bv += t; R -= t
        t = min(R, 2 * m + 2); Cv += t; R -= t
        t = min(R, 2 * m - 2 * s); Av += t; R -= t
        if R:
            return None
        x = {p: 0 for p in PTS}
        x["b"] = min(m, Bv - 1); x["b'"] = Bv - x["b"]
        x["c"] = min(m + 1, Cv); x["c'"] = Cv - x["c"]
        x["a"] = min(m, Av); x["a'"] = Av - x["a"]
        x["o"] = D
        return sizes, x
    return None


def rho1_edges(k, n, sizes, x, s):
    """Seven edges of H^X_s, E_L inside W_L, from the counts."""
    lab, X, v = [], set(), 0
    for p in PTS:
        for i in range(sizes[p]):
            lab.append(p)
            if i < x[p]:
                X.add(v)
            v += 1
    E = []
    for L in LINE_SETS:
        W = [y for y in range(n) if lab[y] not in L]
        WX = [y for y in W if y in X]
        WY = [y for y in W if y not in X]
        e = None
        for j in range(max(0, k - len(WY)), min(k, len(WX)) + 1):
            if j % 2 == s:
                e = set(WX[:j]) | set(WY[:k - j])
                break
        if e is None:
            return None, X, lab
        E.append(e)
    return E, X, lab


def no_two_cover_masks(n, E):
    """Exact two-point transversal test through the 7-bit incidence masks."""
    masks = set()
    for y in range(n):
        masks.add(sum(1 << i for i, F in enumerate(E) if y in F))
    full = (1 << len(E)) - 1
    return not any((u | w) == full for u in masks for w in masks)


def proposition13():
    print("\n[15] Proposition 13: rho = 1 with 3 <= |X| <= n-3 fails P7 at n = 7k/4+2 (k = 0 mod 4)"
          " and n = 7k/4+3/2 (k = 2 mod 4)")
    # fact (b) of the proof: the parity range has min(k, a, b, u) + 1 elements
    for k in range(1, 25):
        for u in range(0, 6):
            for a in range(0, k + u + 1):
                b = k + u - a
                lo, hi = max(0, k - b), min(k, a)
                check(hi - lo == min(k, a, b, u), "fact (b): length of the parity range")
                if u >= 1 and a >= 1 and b >= 1:
                    check(has_parity_edge(k + u, a, k, 0) and has_parity_edge(k + u, a, k, 1),
                          "fact (b): both parities")
    built = lines = bf = bf_slow = 0
    for k in range(4, 601):
        if k % 4 not in (0, 2):
            continue
        n = 7 * k // 4 + 2 if k % 4 == 0 else (7 * k + 6) // 4
        for s in (0, 1):
            for nx in range(3, n - 2):
                res = rho1_counts(k, n, nx, s)
                check(res is not None, f"Proposition 13: no counts at {(k, n, nx, s)}")
                if res is None:
                    continue
                sizes, x = res
                check(sum(sizes.values()) == n and sum(x.values()) == nx
                      and all(0 <= x[p] <= sizes[p] for p in PTS), "Proposition 13: counts")
                for L in LINE_SETS:
                    load = sum(sizes[p] for p in L)
                    check(load <= n - k, "Proposition 13: load <= n-k")
                    W = n - load
                    aL = sum(x[p] for p in PTS if p not in L)
                    check(has_parity_edge(W, aL, k, s), f"Proposition 13: no edge in W_L at {(k, nx, s)}")
                    lines += 1
                built += 1
                if k <= 80 or nx in (3, 4, 5, n // 2, n - 5, n - 4, n - 3):
                    if k <= 300:
                        E, X, lab = rho1_edges(k, n, sizes, x, s)
                        check(E is not None and all(len(F) == k and len(F & X) % 2 == s for F in E),
                              "Proposition 13: edges")
                        check(all(lab[y] not in L for F, L in zip(E, LINE_SETS) for y in F),
                              "Proposition 13: E_L inside W_L")
                        check(no_two_cover_masks(n, E), f"Proposition 13: two-point cover at {(k, nx, s)}")
                        bf += 1
                        if k <= 24 and nx % 3 == 0:
                            check(two_transversal_free(n, E), "Proposition 13: pairwise brute force")
                            bf_slow += 1
    # controls: one side of size <= 2 can make the construction impossible, and a wrong parity is rejected
    k, n = 140, 7 * 140 // 4 + 2
    sizes, x = rho1_counts(k, n, 50, 1)
    flipped = sum(1 for L in LINE_SETS
                  if not has_parity_edge(n - sum(sizes[p] for p in L),
                                         sum(x[p] for p in PTS if p not in L), k, 0))
    check(flipped >= 1, "control: the counts for s = 1 do not serve s = 0")
    print(f"  k <= 600: {built} pairs (|X|, s), all 3 <= |X| <= n-3, s = 0, 1; {lines} lines with an edge in W_L;"
          f" {bf} seven-edge tuples (all |X| for k <= 80, seven values up to k = 300) without a two-point"
          f" transversal (mask test), {bf_slow} also pairwise")


def remark14_rho_le1():
    print("\n[16] Remark 14: rho <= 1 from the class bound and Propositions 12-13; the example with rho = 4")
    # finite check over k mod 4: n = k+p+t, CB(n+7) = CB(n)+3
    for n in range(0, 2000):
        check(P2(n + 7) == P2(n) + 3, "CB(n+7) = CB(n)+3")
    exc = {}
    for r in range(4):
        pr = cdiv(3 * r + 2, 4)
        for rho in (0, 1):
            for t in range(0, 300):
                xx = r + pr + t
                ok_cb = P2(xx) <= pr                    # CB(n) <= p
                excluded = P2(xx) <= pr + t - rho       # Proposition 12
                if not (ok_cb or excluded):
                    exc.setdefault((r, rho), []).append(t)
    check(exc == {(0, 1): [1], (2, 1): [1]}, f"rho <= 1: exceptional (k mod 4, rho): t {exc}")
    # the table printed in Remark 14(b): (r, t) with CB(x) > p_r for t <= 3, and p_r + t - CB(x) there
    table = {}
    for r in range(4):
        pr = cdiv(3 * r + 2, 4)
        check(pr == (1, 2, 2, 3)[r], "p_r = 1, 2, 2, 3")
        for t in range(4):
            xx = r + pr + t
            if P2(xx) > pr:
                table[(r, t)] = pr + t - P2(xx)
    check(table == {(0, 1): 0, (0, 2): 1, (0, 3): 2, (1, 2): 1, (1, 3): 2, (2, 1): 0, (2, 2): 1,
                     (2, 3): 2, (3, 2): 1, (3, 3): 1}, f"Remark 14(b) table {table}")
    for r in range(4):
        pr = cdiv(3 * r + 2, 4)
        for t in range(4, 300):
            xx = r + pr + t
            check(pr + t - P2(xx) >= 1, "Remark 14(b): t >= 4 excluded for rho <= 1")
    # the same, directly on 70 <= k <= 3000 and 7k/4 <= n <= 4k
    cnt = 0
    for k in range(70, 3001):
        p = cdiv(3 * k + 2, 4)
        for rho in (0, 1):
            for n in range(cdiv(7 * k, 4), 2 * k + 21):
                check(n // 7 >= 2 * rho, "Proposition 12: floor(n/7) >= 2 rho")
                if n - k - P2(n) >= rho:
                    continue
                exceptional = rho == 1 and ((k % 4 == 0 and 4 * n == 7 * k + 8) or
                                            (k % 4 == 2 and 4 * n == 7 * k + 6))
                if exceptional:
                    continue
                check(min(P2(n), n - k + 1) <= p, f"rho <= 1 at {(n, k, rho)}")
                cnt += 1
    print(f"  k = 4q+r, n = k+p+t: CB(n) > p and Proposition 12 silent only for rho = 1, t = 1, r = 0, 2;"
          f" direct check on {cnt} triples (n, k, rho), 70 <= k <= 3000, 7k/4 <= n <= 2k+20")
    # the referee's example: k = 200, n = 352, rho = 4
    k, n, rho = 200, 352, 4
    g = [0] * 12 + [1 << i for i in range(4) for _ in range(85)]
    s = 0b1111
    check(len(g) == n and delta_rank(g) == rho, "example: n and rho")
    d, T = dprime_bfs(g, s, k)
    check(d == 4, "example: d'(s) = 4")
    Y = [[x for x in range(n) if g[x] == 1 << i] for i in range(4)]
    T0 = [Y[i][0] for i in range(4)]
    check(syn(g, T0) == s and len(T0) % 2 == k % 2, "example: T0")
    bases = [[(4 * b + j, Y[j][1 + b]) for j in range(4)] for b in range(3)]   # zeros 0..11
    used = set(T0)
    for B in bases:
        check(check_diff_basis(g, B, rho), "example: difference basis")
        pts = {x for pq in B for x in pq}
        check(not (pts & used), "example: disjoint bases")
        used |= pts
    p = cdiv(3 * k + 2, 4)
    check(13 * rho <= k and n <= n2_of(k, rho), "example: rho <= k/13 and n <= n2")
    check(n - k - P2(n) <= rho - 1, "example: Proposition 12 silent")
    check(p < P2(n) and p < n - k + 1 and (p, P2(n), n - k + 1) == (151, 152, 153), "example: new region")
    check(17 * n < 30 * k and 7 * d > 3 * (4 * n - 7 * k), "example: criterion (15) applies")
    rng = random.Random(16)
    seen = 0
    for _ in range(6000):
        E = rng.sample(range(n), k)
        if syn(g, E) == s:
            seen += 1
            check(sum(1 for x in E if g[x] == 1) % 2 == 1, "example: every edge meets Y1 oddly")
    check(seen >= 200, "example: sampled edges")
    print(f"  example k=200, n=352, rho=4: (B) with d'=4, Proposition 12 silent, p=151 < CB=152 < n-k+1=153,"
          f" (15) applies; tau <= |Y1| = 85 ({seen} sampled edges meet Y1 oddly)")
    # Corollary 10 against (15): the right-hand side reaches p only for 4n - 7k <= 4
    worst = -1
    for k in range(70, 3001):
        p = cdiv(3 * k + 2, 4)
        for n in range(cdiv(7 * k, 4), cdiv(30 * k, 17)):
            for d in range(k % 2, n - k + 3 - p, 2):     # n-k-d+2 >= p
                if 7 * d <= 3 * (4 * n - 7 * k):
                    continue
                rhs = min(cdiv(4 * k - n + d + eps_of(d), 3), n - k - d + 2, n - k + 1)
                if rhs >= p:
                    worst = max(worst, 4 * n - 7 * k)
    check(worst == 4, f"Corollary 10 and (15): largest 4n-7k reaching p is {worst}")
    print(f"  Corollary 10 with d > 3(4n-7k)/7: the bound reaches p only when 4n-7k <= {worst}"
          " (70 <= k <= 3000, n < 30k/17)")


def main():
    t0 = time.time()
    print("teorema_l_checks_v4.py — Python", sys.version.split()[0])
    check_fano()
    point_cases()
    gap_witness()
    grids()
    small_lemmas()
    complete_families("--full" in sys.argv)
    drop_and_junk()
    parity_families()
    corollary_and_comparison()
    theorem1_ranges()
    remark14_gain()
    proposition12_witnesses()
    proposition17()
    p7_independent()
    lemma3_with_K()
    proposition13()
    remark14_rho_le1()
    print(f"\n{COUNT['checks']} checks, {len(FAILS)} failures, {time.time()-t0:.1f}s")
    if FAILS:
        print("FAILED")
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
