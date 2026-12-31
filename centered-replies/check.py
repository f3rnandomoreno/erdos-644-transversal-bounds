"""Independent finite checks of the allocations. No search for hypergraphs."""
from itertools import product

if not __debug__:
    raise SystemExit("use Python without -O")


def blocks(k, n, u2, u3):
    a = (n + u2 + u3 + 1 - k) // 2
    b, c = n - a, u2 - a
    d = k - a - b - c
    assert min(a, b, c, d) >= 0 and u3 <= a+d <= u3+1
    return a, b, c, d


def costs(k, T, t, n, z, u2, u3, r03, r12, r13, r23):
    a, b, c, d = blocks(k, n, u2, u3)
    assert c+d+z+r23 <= T
    cap2 = T - max(a+c, b+d+r13)
    cap3 = T - max(a+d+r03, b+c+r12)
    assert min(cap2, cap3, T+t-z) >= 0 and cap2+cap3 >= T+t-z
    return a


def partitions():
    prescribed = centered = 0
    for k in range(1, 41):
        for T in range((3*k+3)//4, k+1):
            gap = 4*T-3*k
            for t in range(gap//2+1):
                for w in range((gap-2*t-3)//3+1):
                    u = (k+w+1)//2
                    assert k-T <= u <= T
                    for p in range(w+1):
                        for x in range(p+1):
                            y = p-x
                            q = min(w, w+x-y)
                            s = w+x-y-q
                            a = costs(k, T, t, u+x, T-u+y, (k+w-s)//2,
                                      (k+w-q)//2, p, p+w-q, w-s, q+s)
                            assert a >= k-T
                            prescribed += 1
                for w in range((gap-2*t-1)//2+1):
                    # Only the largest allowed tolerance is needed to
                    # cover all admissible starting pairs (p,u).
                    e = gap-2*t-2*w-1
                    if w+e == 0:
                        continue
                    for p in range(w+1):
                        lo = max(p, (k+p-e+1)//2)
                        hi = min(k, (k+p+w+2*t+e)//2)
                        for u in range(lo, hi+1):
                            z = T+t+p-u
                            n = min(u, (k+p+w)//2, k+z+w-T)
                            Z = min(z, T+n-k, T+p-n)
                            v, D = T+n-k-Z, T+p-n-Z
                            X, Y = k+w-v, k+w-p
                            x, y = X//2, Y//2
                            if (n+x+y-k) % 2:
                                if X % 2 or not Y % 2:
                                    x += 1
                                else:
                                    y += 1
                            H = abs(2*x-X)+abs(2*y-Y)
                            assert (n+x+y-k) % 2 == 0
                            a = (n+x+y-k)//2
                            b, g = n-a, x-a
                            h = k-n-g
                            assert min(a,b,g,h,n,Z,v,D) >= 0 and a+h == y
                            assert H <= 2 and v <= w and D <= e and Z <= z
                            assert 2*n+D == k+p+v and g+h+Z+v == T
                            assert D == max(0, T+p-n-z, k+p-2*n)
                            assert D <= max(0, k+p-2*u, 2*u-k-p-w-2*t, 1-w)
                            C2, C3 = max(x,k-x+w-v), max(y+p,k-y+w)
                            assert 2*(C2+C3-T-Z+t) == 3*k+2*t+2*w+D+H-4*T
                            assert max(C2,C3) <= T and C2+C3 <= T+Z-t
                            centered += 1
    return prescribed, centered


def distributions(r):
    for x in range(r+1):
        for y in range(r-x+1):
            for m in range(r-x-y+1):
                yield x, y, m, r-x-y-m


def routes():
    # Up to relabeling, all pairs of exterior sets of size at most seven.
    # It suffices to allocate r omissions. Surplus omissions can be ignored.
    cases = [0, 0, 0]
    for w in range(8):
        for p, r, v in product(range(w+1), repeat=3):
            P = set(range(p))
            for i in range(min(p, r)+1):
                Q = set(range(p-i, p-i+r))
                s = len(P-Q)
                for x, y, m, n in distributions(r):
                    a = b = j = g = 0
                    if v-s <= y:
                        cases[0] += 1
                        b = max(0, v-s)
                        h, ell = s+2*b-v, v
                    elif w-v-s <= m+n:
                        cases[1] += 1
                        e = max(0, w-v-s)
                        j, g = min(e, m), max(0, e-m)
                        h, ell = w-v-e, s+e-w+v
                    else:
                        cases[2] += 1
                        a = max(0, (s+r-w+1)//2)
                        h, ell = 0, a
                    assert 0 <= a <= x and 0 <= b <= y and 0 <= j <= m and 0 <= g <= n
                    assert min(h, ell) >= 0
                    # Choose actual points for veto 12, common ones first.
                    order = sorted(P & Q) + sorted(P-Q)
                    mark = set(order[:max(0, p-h)])
                    mark.update(sorted(Q-mark)[:max(0, len(Q-mark)-ell)])
                    assert len(mark) <= w+a-b
                    assert len(P-mark) <= h and len(Q-mark) <= ell
                    spare = (p+b+g-a-len(P & Q), w-v+a+b-j-g-h, v+j-ell)
                    assert min(spare) >= 0 and sum(spare)-min(spare) >= w
    return cases


def prices():
    for a,b,c,g,f in product((0,1), repeat=5):
        if a+b+c+g > 3:
            continue
        p = a+b+c >= 2
        x = a+b+c > 0
        assert (a+b+c+g+f == 4) + (a+b+c+g+f >= 3) == (
            (a+b+c == 3 or (p and g)) + ((p or (g and x)) and f))
    # Branch upper envelopes, including all distant-pair deficits.
    count = 0
    for k in range(1, 1001):
        for T in range((3*k+3)//4, min(k, (5*k+1)//6)+1):
            d = k-T
            for t in range(d+1):
                u = (33*k+7-38*T-2*t)//6
                v = (9*k+2-10*T-t)//3
                assert max(d-1, v) <= u
                if 5*T <= 4*k+2:
                    assert max((7*k+1-8*T)//2, 2*d-t-1) <= 6*k+1-7*T
                padded = (57*k+9-66*T)//10
                assert max((16*k+2-18*T-5*t)//5, d-t, (7*k+1-8*T)//2) <= padded
                count += 1
    k, T = 13000, 9880
    old = max((60*k-67*T-5)//13, (14*k-15*T-1)//4)
    new = (33*k+7-38*T)//6
    seven = 6*k+1-7*T
    padded = (57*k+9-66*T)//10
    assert (old, new, padded, seven) == (9079, 8927, 8892, 8841)
    return count, old, new, padded, seven


def weights():
    from fractions import Fraction as Q
    count, N = 0, 144
    for A in range(3*N//4, 5*N//6+1):
        for U in range(A, N+1):
            a, u = Q(A,N), Q(U,N)
            r = 1-a/u
            for S in range(int(N*r)+1):
                s = Q(S,N)
                e = u-a-u*s
                b = (2+e)/(4-s)
                loss = 2*b-1
                assert loss == 1-2*b+b*s+e
                assert (4-s)*(2+u-a)-(8+4*e) == s*(3*u+a-2) >= 0
                t = 2*(s+e)+loss
                assert t <= max((18+u-a)/8, 5*u/2)*r
                for x in (a-Q(3,4), t/4):
                    if 4*x <= t:
                        assert min(a*(90+8*x)/(90-152*x), a+8*x/5) <= u
                count += 1
    assert 1+min(Q(5,6)*(90+Q(8,12))/(90-Q(152,12)), Q(5,6)+Q(8,60)) == Q(59,30)
    for m in range(1,10001):
        k, T, q = 4*m+1, 3*m+1, 3*m
        assert 6*k-3*(7*m+2) == q == 3*(k-T)
        assert 7*T+q == 6*k+1 and 66*T+10*q == 57*k+9
    return count, 10000


def chord():
    from fractions import Fraction as Q
    from itertools import combinations_with_replacement
    def separate(a):
        return min(2*a/(5-4*a), (13*a-6)/5)
    assert 1 + separate(Q(3,4)) == Q(7,4)
    assert 1 + separate(Q(10,13)) == Q(9,5)
    assert 1 + separate(Q(5,6)) == Q(59,30)
    assert 1 + separate(Q(11,13)) == 2
    roots = 0
    for i in range(13*21, 4*13*21):
        a = Q(i, 4*13*21)
        if a < Q(3,4) or a > Q(11,13):
            continue
        x = a-Q(3,4)
        old = min(a*(90+8*x)/(90-152*x), a+8*x/5)
        assert (separate(a)>old) == (0<x and a<Q(17,21))
        assert separate(a) >= old
        if a <= Q(10,13):
            assert separate(a)==Q(3,4)+5*x/(2*(1-2*x))
        else:
            assert separate(a)==(13*a-6)/5
        roots += 1
    # Each extreme is attained by taking the smallest losses, including ties.
    # Work in units of half a point to avoid floating-point arithmetic.
    small = large = 0
    for k in range(2, 15):
        for loss in combinations_with_replacement(range(3), k):
            S = sum(loss)
            if 2*S > k:
                continue
            L = [sum(loss[:t]) for t in range(k+1)]
            for T in range((3*k+5)//4,k+1):
                for B in range(1,T+1):
                    t = loss[B-1]
                    for j in range(k+1):
                        for f in range(k-B+1):
                            beta = max(0, B-j-f, T-k+B-f)
                            assert T*(L[B]-(L[B+f]-L[B])-L[j]) <= S*beta
                            if t*T <= S:
                                small += 1
                            else:
                                large += 1
    return roots,small,large



def shifted():
    # Test the endpoints of both centred intervals for all possible counts.
    keep = replace = 0
    for d in range(1,21):
        for k in range(5*d,6*d+2):
            for e in range(1,d):
                for s in range(1,e):
                    for g in range(1,s+1):
                        c, a = s-g, e-s+g
                        eta = 1+max(0,a-2*g)//2
                        u = (k-eta+1)//2
                        assert 2*d <= u <= k-d
                        assert k-eta <= 2*u <= k-eta+1
                        assert 2*u+a-2*g <= k+eta
                        # Keeping G gives n-f <= u-g, with f <= a.
                        for n in range(u+1,u-g+a+1):
                            for f in {n-u+g,a}:
                                assert k-a-2*c-eta <= 2*n-f <= k+eta
                                keep += 1
                        # Replacing G leaves f' <= e-c', delta <= c'.
                        for cp in range(s+1):
                            for f in {0,e-cp}:
                                for loss in {0,cp}:
                                    assert k-e-cp-eta <= 2*u-f-2*loss <= k+eta
                                    replace += 1
    # Compare both affine estimates after integer rounding.
    cases = 0
    for k in range(1,2401):
        for T in range((3*k+3)//4,(5*k+1)//6+1):
            worst = max(6*k+1-7*T,(71*k+11-82*T)//14)
            if 16*T <= 13*k+16:
                assert worst == 6*k+1-7*T
            if 16*T >= 13*k+3:
                assert worst == (71*k+11-82*T)//14
            cases += 1
    assert (71*12000+11-82*10000)//14 == 2286
    return keep, replace, cases


if __name__ == "__main__":
    print("Prescribed and centered partitions:", partitions())
    print("Three transfer cases:", routes())
    print("Branch tests, former and new maxima:", prices())
    print("Rational weights and sharp layers:", weights())

    print("Limiting ratios and both slopes:", chord())
    print("Both anchor choices and disjunction:", shifted())
