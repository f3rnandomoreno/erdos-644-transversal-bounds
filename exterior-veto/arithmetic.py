"""Independent finite checks of the arithmetic and the fixed-pair comparison.
No script here assumes that a P7 family realizing a scalar tuple exists.
"""
from pathlib import Path
from hashlib import sha256
from itertools import combinations
import re

here = Path(__file__).resolve().parent


def require(test, *args):
    if not test:
        raise ValueError(args)


def check_mixed():
    # m is the first prohibited intersection. Test the tightest width
    # and budget and every feasible first intersection above a+delta.
    count = contacts = 0
    for m in range(1, 21):
        for R in range(1, 22):
            for delta in range(R + 1):
                for a in range(m, m + R + 2):
                    if 2*a + delta < 2*m + R - 1:
                        continue
                    length = a + m + R
                    t = a + R
                    n = length + t + R
                    first_cost = a + delta
                    remaining_outside = max(0, n - length - delta - (t - first_cost))
                    require(length - remaining_outside == m)
                    count += 1
                    for x in range(max(m, a + delta + 1), m + R + 1):
                        pair_union = 2*length + delta - x
                        need = pair_union - (2*a + delta)
                        require(0 <= need <= t)
                        outside = max(0, n - pair_union - (t - need))
                        require(length - outside > 2*(m - 1), m, R, delta, a, x)
                        contacts += 1
    print("Positive allowance", count, "parameter choices and", contacts, "first contacts")


def check_interval():
    count = joint = short = 0
    for m in range(0, 36):
        for C in range(1, 40):
            for a in range(m + 1, m + C + 4):
                if 2*a <= 2*m + C:
                    continue
                t = a + C
                k = a + m + C
                n = k + t + C
                require(min(k, 2*a-C) > 2*m)
                for x in range(a + 1, m + C + 1):
                    require(x + t >= 2*(m + C))
                if a <= m + 1:
                    require(a == m + 1 and C == 1)
                    require(m + t >= 2*(m + C))
                    short += 1
                else:
                    x = m + C + 1
                    if a < x:
                        outside = max(0, n - (2*k-x) - (t-a))
                        require(k - outside > 2*m)
                        require(k - a <= m + C)
                        joint += 1
                count += 1
    print("Zero allowance", count, "parameter choices,", short, "short and", joint, "common vetoes")


def ceil_div(x, y):
    return (x + y - 1) // y


def comparison():
    exceptional = []
    projected = []
    for lam in range(2, 100001):
        new = ceil_div(5*lam+2-3*(lam % 2), 9)
        initial = ceil_div(5*lam-3, 9)
        old = ceil_div(12*lam+10, 23)
        proj = ceil_div(17*lam+13, 32)
        require(new >= initial)
        if old > new:
            exceptional.append(lam)
            require(old == new+1)
        if proj > new:
            projected.append(lam)
            require(proj == new+1)
        if lam >= 22:
            require(23*(5*lam-1) >= 9*(12*lam+10))
            require(32*(5*lam-1) >= 9*(17*lam+13))
        # Least support of the initial centred triple and least admissible
        # fourth-row contribution there. Neither quantity asserts attainment.
        c = lam // 2
        w = max(0, ceil_div(2*lam+2-3*c, 9)) if 3*c < 2*lam else 0
        require(c+w >= new)
        require(3*ceil_div(2*lam, 3) >= 2*lam)
    require(exceptional == projected == [5, 7, 9, 11], exceptional, projected)
    print("Quartet comparison for 99999 margins. Stronger preceding integer bounds at", exceptional)


def mask_test():
    edges = list(combinations(range(4), 2))
    star = [set(j for j, edge in enumerate(edges) if i in edge) for i in range(4)]
    matching = [set([j, 5-j]) for j in range(3)]
    require(all(g & f for g in star for f in star + matching))
    for m in range(1, 2001):
        part = [(9*m+i)//4 for i in range(4)]
        require(sum(part) == 9*m and min(part) > 0)
        costs = [sum(part[i] for i in edge) + 3*m for edge in edges]
        value = ceil_div(15*m, 2) + int(m % 4 == 2)
        require(max(costs) == value, m, costs)
        require(all(3*m < s <= value for s in costs))
        # Every veto meets both reference rows.
        if m % 3 == 0 and m >= 9:
            n = m // 3
            require(value <= 23*n-1)
            require((5*(23*n-1) > 38*m) == (n >= 6))
            require((11*(23*n-1) > 84*m) == (n >= 12))
            require((2 + ceil_div(38*m, 5) < 23*n) == (n >= 15))
    print("Six-veto upper construction for 2000 scales. Thresholds at n = 3, 6, 12 and 15")



def projected_counts():
    # Test all nonempty uniform families satisfying the covering condition
    # for n <= 6, 1 <= ell <= n and binom(n,ell) <= 15, with every R for
    # which the projection criterion requires a value i < ell.
    from math import comb
    checked = 0
    uses = 0
    for n in range(1, 7):
        S = (1 << n) - 1
        grade = [[x for x in range(S+1) if x.bit_count() == j] for j in range(n+1)]
        for ell in range(1, n+1):
            layer = grade[ell]
            if len(layer) > 15:
                continue
            for R in range(n-ell+1):
                wanted = set()
                for b in range(R, n-ell+1):
                    M = n-ell-b
                    tail = sum(comb(M,j) for j in range(R))
                    for i in range(ell):
                        D = ell+R-b-i
                        if 0 <= D <= M and comb(M,D)*comb(b,R) > comb(ell+R,R)*tail:
                            wanted.add(i)
                covers = [sum(1 << j for j,x in enumerate(layer) if x & u == x)
                          for u in grade[ell+R]]
                if not wanted:
                    continue
                for mask in range(1,1 << len(layer)):
                    if not all(mask & hit for hit in covers):
                        continue
                    checked += 1
                    fam = [x for j,x in enumerate(layer) if mask >> j & 1]
                    contacts = {(x & y).bit_count() for x in fam for y in fam}
                    require(wanted <= contacts, n,ell,R,wanted,fam)
                    uses += len(wanted)
    require(uses > 0)
    print("Small projection families", checked, "prescribed contacts", uses)


def endpoint_test():
    from math import comb
    from functools import lru_cache

    @lru_cache(maxsize=16384)
    def tail(M, R):
        return sum(comb(M,j) for j in range(R))

    def test(k,T,L,v,C,e):
        t = T-v
        h = int(C+e == 0)
        ell = k-e
        i = 2*T-k-C-3*e-h
        b = C+e-1+ceil_div(k+C,4)
        require(0 <= i < ell)
        require(i >= 2*(k-T)+e and (e or i > 2*(k-T)))
        require(2*T <= k+t+C+e+h and C+e+h > 0)
        require(k+C+3*e+h+i == 2*T)
        trials = 0
        # The smallest, largest and middle attainable support excess.
        for R in {0,(C+e)//2,C+e}:
            n = ell+t+R
            M, D = n-ell-b, ell+R-b-i
            require(R <= b <= n-ell and 2*R <= D <= M-2*R and 10*R <= M)
            require(comb(ell+R,R)*tail(M,R) < comb(M,D)*comb(b,R))
            trials += 1
        return trials

    trials = 0
    supports = 0
    for k in range(2, 281):
        for T in range((3*k+5)//4,k+1):
            L = 4*T-3*k
            d = k-T
            require(L >= 2)
            for C in range(min(L, max(0, (2*k-9*L)//31 + 1))):
                vmax = min(d-2*C, (2*k-31*C-9*L)//4)
                if vmax < 0:
                    continue
                e = (L-C)//4
                for v in {0,vmax//2,vmax}:
                    trials += test(k,T,L,v,C,e)
            for N in range(k+T,min(5*T-2*k, (58*k+9)//32+1)):
                vmax = min(d,(58*k+9-32*N)//4,(17*k+1-9*N)//5)
                for v in ({0,vmax} if vmax>=0 else ()):
                    C = N-k-T
                    require(2*L+5*C+1 <= k)
                    supports += test(k,T,L,v,C,0)
    print("Endpoint binomial comparisons", trials, "zero loss", supports)


def growth_test():
    quads = 0
    steps = 0
    for L in range(2, 801):
        for c in range(L+1):
            w = ((L-c)//4+1) if c < L else 0
            g, gp = L-c, max(0,L-c-w)
            require((4*gp < 3*g) if g else (gp == 0))
            steps += 1
            if 2*c < L-L%2:
                continue
            if 8*c >= 5*L+2-3*(L%2):
                require(5*c >= 2*L+2)
            else:
                require(8*L+23*c <= 23*L)
                require(8*(c+w) >= 5*L+2-3*(L%2))
                require(8*(c+w) >= 2*L+2+6*c)
            if 9*c >= 5*L+2-3*(L%2):
                require(12*(c+w) >= 8*L+5-3*(L%2))
            quads += 1
    print("Gap updates", steps, "quartet comparisons", quads)


def dependency_test():
    lines = (here / "axioms.txt").read_text().splitlines()
    corpus = list(here.glob("*.lean"))
    names = [re.match(r"'([^']+)'", x).group(1) for x in lines]
    require(len(lines) == len(set(names)) == 96)
    for name in ("ExteriorPressure.robust", "ExteriorPressure.quartet",
                 "SharedTrace.interval", "SharedTrace.witness", "SharedTrace.quartet"):
        require(name in names)
    require(len(corpus) == 34)
    print("Dependency list", len(corpus), "modules,", len(names), "reports")
    for name in ("SharedTrace", "SharedBudget", "SharedQuartet"):
        source = (here / (name + ".lean")).read_bytes()
        print(name, sha256(source).hexdigest())


if __name__ == "__main__":
    check_mixed()
    check_interval()
    comparison()
    mask_test()
    projected_counts()
    endpoint_test()
    growth_test()
    dependency_test()
    print("Independent finite checks passed.")
