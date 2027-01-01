"""Independent finite tests for Parts II and IV. Python 3.10+."""
from itertools import combinations
from functools import lru_cache
from math import comb

if not __debug__:
    raise SystemExit("use ordinary Python, not -O")


def tau(rows):
    if not rows:
        return 0
    points = set().union(*rows)
    for k in range(1, len(points) + 1):
        for v in combinations(points, k):
            if all(row.intersection(v) for row in rows):
                return k
    raise AssertionError("an empty row was supplied")


def quantifiers():
    x = frozenset(range(3))
    y = frozenset(range(6, 9))
    left = [x] + [(x - {i}) | {i+3} for i in x]
    right = [y] + [frozenset([i, 2*i, 2*i+1]) for i in y]
    rows = left + right
    assert len(set(rows)) == 8 and all(len(r) == 3 for r in rows)
    assert tau(left) == 2 and tau(right) == 3 and tau(rows) == 5
    assert tau(rows[:5]) > 2
    data = {}
    for s in range(3):
        t = 2-s
        good = []
        for f in rows:
            gamma = [g for g in rows if tau([r for r in rows if f & g & r]) > t]
            if tau(gamma) > s:
                good.append(f)
        data[s] = set(good)
    assert x in data[1] and y in data[0] and y in data[2]
    assert not set.intersection(*data.values())
    print("Separate divisions and empty joint family", [len(data[i]) for i in range(3)])


def gamma(a):
    return [0, 3, 2, 3][a % 4]


def loads(v):
    return [max(v[0]+v[h], sum(v)-v[0]-v[h]) for h in (1, 2, 3)]


def assignments():
    count = 0
    for a in range(161):
        for b in range(37):
            for s in range(b+1):
                t = b-s
                q = max(b, 2*b-a//3)
                i, j = max(s, t-a//3), max(t, s-a//3)
                p, e = max(i-j, 0), max(j-i, 0)
                k = a-e-3*p
                assert k >= 0 and i+j <= q and i >= s and j >= t
                v = [(k+3-u)//4 for u in range(4)]
                w = [v[0]+e] + [v[l]+p for l in (1, 2, 3)]
                assert sum(w) == a
                base = loads(v)
                adjusted = [max(w[0]+w[h]+i, a-w[0]-w[h]+j) for h in (1, 2, 3)]
                assert adjusted == [z+p+e+i for z in base]
                assert max(adjusted)*2 <= a + 3 + q
                assert 2*sum(adjusted) == 3*a+3*(i+j)+gamma(k)
                if q > b:
                    assert a < 3*b and a+q <= 4*b
                    assert a+3*q <= 6*b+2
                count += 1
    print("All opposite-edge assignments, a up to 160 and b up to 36", count)


def transfers():
    counts = [0, 0]
    for lam in range(1, 513):
        for b in range(lam//5+2):
            for branch, (z, w, u, v, c) in enumerate(((11, 21, 63, 17, 16),
                                                       (5, 9, 28, 8, 7))):
                top = (z*lam-u*b-v)//w
                if top < 0:
                    continue
                assert lam >= 5*b+2
                if b:
                    assert 2*top+10*b+5 <= 2*lam
                assert w*top+u*b+c < z*lam
                counts[branch] += top+1
        if lam >= 2:
            t = (lam-2)//13
            assert 35*t+9*lam <= 12*lam and 65*t+8 <= 5*lam
    print("Integer parameter triples through margin 512", counts)


def loss_at_one_point():
    count = 0
    for m in range(1, 2049):
        for z in (0, 1, 2, 92*m-1, 92*m):
            n = 108*m+z
            low = (100*m if z <= 1 else 108*m+1) - z
            assert low >= 16*m+1 and n+2*low > 220*m+12
            assert 14*low > 220*m
            if z < 92*m:
                assert n+1+low > 208*m and 13*low > 208*m
                assert low+11 < 2*(low-1)
            assert 216*m+2 <= 220*m and 208*m+1 <= 212*m
            count += 1
    print("Deletion-pool endpoint bounds for 1 to 2048", count)

def price_checks():
    costs = 0
    for d, coefficient, rebate in [(15, 39, 8), (31, 79, 16)]:
        for B in range(1025):
            paid = 0
            for i in range(2*d+1):
                best = max(B-d*t+i*t for t in range(B//d+1))
                assert best == B+max(0, i-d)*(B//d)
                paid += best
                costs += 1
            assert paid+rebate*(B % d) == coefficient*B
    checks = 0
    for n in range(1, 21):
        for c in range(13):
            for m in range(n+1):
                for t in range(c+2):
                    s = (c+t-n*t)//2
                    if s < 0:
                        continue
                    u = m*t
                    assert 2*(s+u)+n*t <= c + u+(m+1)*t
                    checks += 1
    print("Exact prices and ordered charge endpoints", costs, checks)


def small_survivors():
    # N=2, h=3, b=0 on the full four-point support.
    # A row mask is a point subset. A family mask has one bit per nonempty row.
    sets = range(16)
    rows = range(1, 16)
    bit = {a: 1 << (a-1) for a in rows}
    miss = [sum(bit[a] for a in rows if not a & x) for x in sets]
    allsets = miss[0]
    veto = sorted(sets, key=int.bit_count)
    assert 2*4 < 3*3

    @lru_cache(None)
    def cover(m):
        return next(x.bit_count() for x in veto if not miss[x] & m)

    def supports(m, f, P, s, t):
        eligible = sum(bit[g] for g in rows if bit[g] & m
                       and cover(m & ~miss[f & g & P]) > t)
        return cover(eligible) > s

    rules = (((0, 1),), ((1, 0), (0, 2)))

    @lru_cache(None)
    def bad(m, r):
        result = 0
        for f in rows:
            if not (m & bit[f]) or f.bit_count() < 3:
                continue
            if any(not supports(m, f, P, s, t) for P in sets if (P & f).bit_count() >= 3
                   for s, t in rules[r]):
                result |= bit[f]
        return result

    samples = [0, 0]
    different = [0, 0]
    nontrivial = [0, 0]
    for m in range(1, allsets+1):
        for r, price in enumerate((1, 3)):
            # An ordinary exceptional set may remove some of the necessary replies.
            # The stronger test recomputes all replies in the surviving family.
            badrows = bad(m, r)
            assert cover(badrows) <= (1 if r == 0 else 2)
            X = next(x for x in veto if not bad(m & miss[x], r))
            assert X.bit_count() <= price
            if badrows:
                nontrivial[r] += 1
            if any(not (miss[x] & badrows) and bad(m & miss[x], r)
                   for x in veto if x.bit_count() == cover(badrows)):
                different[r] += 1
            samples[r] += 1
    print("Four-point families, exceptional and surviving tests", samples)
    print("Nonempty exceptional families", nontrivial)
    print("A minimum exceptional veto can lose continuations", different)


def schedules():
    depth = 0
    for i in range(2, 101):
        # Threshold rho=1/q, integer update with 1/binomial(N+1,3).
        q = i
        for _ in range(4):
            n = 8*q
            qnext = comb(n+1, 3)
            # k chosen at and just beyond the rounding threshold.
            for k in (n+1, (n+1)*qnext+1):
                h, w, b = k//(2*q), k//(2*q), k//qnext
                assert h+w <= k//q
                assert 2*k+comb(n+1, 3)*b < (n+1)*h
                assert b+1 >= k//qnext
                depth += 1
            q = qnext
    print("Adaptive depth and rounding checks", depth)


if __name__ == "__main__":
    quantifiers()
    assignments()
    transfers()
    loss_at_one_point()
    price_checks()
    small_survivors()
    schedules()
    print("All checks passed.")
