"""Independent finite checks for the integer bounds and the optional assignment."""
from itertools import combinations
from math import comb

def gamma(k):
    return [0, 3, 2, 3][k % 4]


def designs():
    labels = list(combinations(range(6), 3))
    rows = [{j for j, t in enumerate(labels) if i in t} for i in range(6)]
    assert all(len(r) == 10 for r in rows)
    assert all(len(a | b) == 16 for a, b in combinations(rows, 2))
    assert all(sum(x in r for r in rows) == 3 for x in range(20))
    # Order of the seven positions is A, B, C, P, Q, R, S.
    lines = [{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6},
             {2, 3, 6}, {2, 4, 5}]
    assert all(sum({i, j} <= e for e in lines) == 1 for i, j in combinations(range(7), 2))
    masks = [{i for i in range(7) if a & (1 << i)} for a in range(128)]
    free = [x for x in masks if not any(t <= x for t in lines)]
    assert all(len(x | y) < 7 for x in free for y in free)
    print("Twenty blocks and seven lines verified,", len(free), "line-free masks")


def costs(limit):
    count = 0
    for k in range(1, limit + 1):
        a, b, c, d = [(k + j) // 4 for j in (3, 2, 1, 0)]
        h = [max(a+b, c+d), max(a+c, b+d), max(a+d, b+c)]
        assert sum([a, b, c, d]) == k
        assert 2*sum(h) == 3*k+gamma(k)
        assert 2*max(h) <= k+gamma(k)
        larger = (k+1)//2
        smaller = k-larger
        f, g = (larger+1)//2, larger//2
        i, j = (smaller+1)//2, smaller//2
        m2, m3 = max(f+i, g+j), max(f+j, g+i)
        assert m2+m3 <= k+1 and 2*m2 <= k+2 and 2*m3 <= k+1
        for T in range((3*k+3)//4, k+1):
            slack = 4*T-3*k-gamma(k)
            for s in range(slack//4+1):
                for t in range((slack-4*s)//4+1):
                    for r in range((slack-4*s-4*t)//2+1):
                        excess = (slack-2*r-4*s-4*t)//2
                        caps = [T-h[0]-r, T-h[1]-2*s, T-h[2]-2*t]
                        assert min(caps) >= 0 and sum(caps) >= T+excess
                        count += 1
    print("All maximal support budgets through rank", limit, "verified,", count, "cases")


def transfers(limit):
    count = [0, 0]
    for L in range(2, limit+1):
        r = (L-2)//13
        assert 65*r+8 <= 5*L and 35*r+9*L <= 2*(6*L)
        for u in range((5*L-8)//56+1):
            for C in range((11*L-126*u-17)//21+1):
                assert 2*L > 3*C and 6*u+2 <= L
                assert (2*L+2-3*C+8)//9 > 2*C+14*u+2-L
                count[0] += 1
            for C in range((5*L-56*u-8)//9+1):
                assert C < L and 6*u+2 <= L
                assert (L+1-C+3)//4 > 2*C+14*u+2-L
                count[1] += 1
    print("Exterior transfers through margin", limit, "verified,", count, "cases")


def example(limit):
    for m in range(1, limit+1):
        k, T, L = 120*m, 92*m, 8*m
        assert 4*T == 3*k+L and L >= 8+gamma(k)
        assert 160*m > 108*m+3
        assert 4*(64*m+1) > 250*m and 33*7*m > 220*m
        assert 8*(12*m-3) >= 2*L+2
        assert 4*(12*m-3) >= L+1
        union = k+T+12*m-3
        assert 6*T <= k+2*union and 29*T+2 <= 6*k+9*union
    print("Separation constants through m =", limit, "verified")


def assignment(n):
    m = n*n
    a, b = 10*n, 20*n
    size = a*b
    assert size == 200*m
    reserve = 30*(a+b)-900
    assert size-reserve-8 >= 170*m
    requests = comb(size, 2)*size*(24*m)*(24*m-1)*size
    assert requests*(2**m) < 2**(30*m)
    # Test every residual sum at the explicit threshold. At most sixteen
    # indices are forbidden by the eight points. A coincidence costs one.
    for x in range(a):
        for y in range(b):
            pairs = [((j, (y-j) % b), ((x-j) % a, j)) for j in range(30)]
            assert len({p for p, q in pairs}) == 30
            assert len({q for p, q in pairs}) == 30
            assert sum(p == q for p, q in pairs) <= 1
            assert all((p[0]+q[0]) % a == x and (p[1]+q[1]) % b == y for p, q in pairs)
    print("All", size, "residual sums and the reservation count verified at n =", n)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    designs()
    costs(96)
    transfers(500)
    example(2048)
    assignment(31)
    print("Finite checks passed.")

