"""Independent finite checks. No assumption that the scalar inputs are realizable."""
from itertools import combinations_with_replacement


def require(condition):
    if not condition:
        raise AssertionError("finite check failed")


def cuts():
    # A subset of the 16 incidence masks occurs outside the proposed cut.
    # Row intersections depend only on this subset, including the empty mask.
    indices = (1, 2, 4, 8)
    full = 15
    cells = range(16)
    candidates = []
    for i in indices:
        candidates.append(sum(1 << x for x in cells if x & i))
        candidates.append(sum(1 << x for x in cells
                              if (x & (full ^ i)).bit_count() >= 2))
        candidates.append(sum(1 << x for x in cells
                              if ((x & i) and (x & (full ^ i))) or x == (full ^ i)))
    require(len(set(candidates)) == 12)
    edges = [(1 << a) | (1 << b) for a, b in combinations_with_replacement(cells, 2)
             if a | b == full]
    for outside in range(1 << 16):
        require((not any(m & outside == m for m in edges)) ==
                any(not (m & outside) for m in candidates))
    print("Four-row cut tests:", 1 << 16)


def orientations():
    # All choices of three nonempty rows on four points, modulo their order,
    # with empty intersection. The fourth row and both further rows are free.
    pts = (1, 2, 4, 8)
    rows = range(1, 16)
    pairs = tuple(a | b for a, b in combinations_with_replacement(pts, 2))
    def endpoints(edges):
        ans = 0
        for e in edges:
            ans |= e
        return ans
    frames = tested = forward = reverse = 0
    for a, b, c in combinations_with_replacement(rows, 3):
        if a & b & c:
            continue
        for d in rows:
            edges = [e for e in pairs if e & a and e & b and e & c and e & d]
            if not edges:
                continue
            live = endpoints(edges)
            require(live & ~(a | b | c) == 0)
            frames += 1
            for z in range(16):
                if z & ~live or not all(e & z for e in edges):
                    continue
                side = live & ~z
                for f in rows:
                    if f & z:
                        continue
                    left = side & f
                    oriented = [e for e in edges if e & f]
                    n = endpoints(oriented) & z
                    require(endpoints(oriented) == left | n)
                    for g in rows:
                        surviving = endpoints(e for e in oriented if e & g)
                        if not g & n:
                            fresh = left & g
                            partners = endpoints(e for e in edges if e & fresh) & z
                            require(surviving == fresh | partners)
                            forward += 1
                        if not g & left:
                            require(not (surviving & ~(left | (g & n))))
                            reverse += 1
                        tested += 1
    print("Frames, two replies, forward and reverse checks:", frames, tested, forward, reverse)


def counts():
    # All membership profiles in the five-row proof of (8).
    total = 0
    for m in range(32):
        a,b,d,f,g = (bool(m & (1 << i)) for i in range(5))
        if d and (a or b) and (f or g):
            continue
        degree = sum([a,b,f,g])
        value = (degree == 4) + (degree >= 3) + (d and degree == 2)
        rhs = (a and b and (d or f or g)) + (d and f and g) + (f and g and (a or b))
        require(value == rhs)
        total += 1
    print("Admissible five-row masks:", total)
    for m in range(64):
        r = m.bit_count()
        require(r*(r-1) == 2*r + r*max(r-3,0) - 2*int(r in (1,2)))
    print("Six-row degree identities:", 64)


def rounding():
    n = 0
    for k in range(1,1201):
        for T in range((3*k+3)//4,k+1):
            d = k-T
            lam = 4*T-3*k
            b, j, c = lam//2, lam//4, (k+1)//2
            s = (3*k+3)//4
            require(T-c == d+b and s+j == T and j//2 == lam//8)
            require(27*(k-s) <= 10*T and 160*s >= 117*k)
            require(2*T-k-c == b)
            for q in {0, 1, j, j+1, j+2, b, k}:
                require((q+min(q,b-j) > b+1) == (q >= j+2))
            opt = k-(10*T)//27
            require(0 <= opt <= T and 27*(k-opt) <= 10*T)
            require(54*((T-opt)//2+1) > 37*T-27*k)
            require(12*(5*((5*T)//9+1)-2*k)>k)
            r = (7*T-5*k)//9
            u = (2*T-k)//3
            require(r >= k//36 and 27*(k+r) <= 37*T)
            require(d+r <= T-u and 2*d+r <= T)
            require(3*T-2*k-3*r+2 > u)
            require(2*T-k-2*u+2 > u)
            require(3*T-2*k+1-2*r+2 > u)
            require(4*T-2*k-2*d >= 2*T-k)
            require(6*(u+1) > k and 3*(u+1) > 2*T-k)
            n += 1
    print("Integer parameter pairs:", n)
    k,T = 1200,912
    b,j = (4*T-3*k)//2,(4*T-3*k)//4
    require((b,j, (T+b)//2+1, b+1, b-j+1, 5*T//9+1) ==
            (24,12,469,25,13,507))


if __name__ == "__main__":
    cuts()
    orientations()
    counts()
    rounding()
    print("All finite checks passed.")
