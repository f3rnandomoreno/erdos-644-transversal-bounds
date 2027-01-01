"""Direct small-set checks for the deletion argument in Part V.

Enumerate every family on four labels, including the empty family and
the empty row. A veto or an erasure is also an arbitrary subset.
"""
from functools import lru_cache


def subsets(u):
    p = u
    while p:
        yield p
        p = (p - 1) & u
    yield 0


def check(a, b):
    small = range(16)
    size = int.bit_count
    miss = [sum(1 << f for f in small if not f & z) for z in small]
    hits = {p: sum(1 << f for f in small if size(p) < b*size(f & p))
            for p in small}
    vetoes = {p: [z for z in small if a*size(z) <= size(p)] for p in small}
    freq = {}
    starts = failures = productive = 0

    @lru_cache(None)
    def bad(m, u):
        for p in sorted(subsets(u), key=size):
            if p:
                for z in vetoes[p]:
                    if not m & hits[p] & miss[z]:
                        return p, z
        return None

    @lru_cache(None)
    def play(m, p):
        # Exhaust the single-step erasure and veto choices. The remaining
        # target is a subset of u, so the same test applies to it again.
        if not p:
            return
        for w in subsets(p):
            if 2*size(w) <= size(p):
                for z in small:
                    if 2*a*size(z) <= size(p):
                        assert any((1 << f) & m and not f & z and
                                   size(p) < 2*b*size(f & p & ~w)
                                   for f in small)

    for original in range(1 << 16):
        for l in (7, 15):
            x, u = 0, l
            steps = 0
            while (block := bad(original & miss[x], u)) is not None:
                p, z = block
                assert p & u == p and p
                assert a*size(z) <= size(p)
                u &= ~p
                x |= z
                steps += 1
            rest = original & miss[x]
            assert a*size(x) + size(u) <= size(l)
            assert all(b*size(f & (l ^ u)) <= size(l) - size(u)
                       for f in small if rest & (1 << f))
            for p in subsets(u):
                play(rest, p)
            freq[steps] = freq.get(steps, 0) + 1
            failures += (steps > 0)
            productive += bool(rest and x and u)
            starts += 1
    print("a, b, runs, nontrivial removals, X and U and survivors nonempty",
          a, b, starts, failures, productive)
    print("Steps", sorted(freq.items()))


def depth():
    count = 0
    for b in range(4, 101):
        for n in range(1, 21):
            for h in (1, 2, 101, 1000000007):
                low = (2*b)**n*h
                for p in (low, low+1, 2*low-1):
                    erased = p//2
                    after = (p - erased)//b + 1
                    assert after >= (2*b)**(n-1)*h
                    assert 2*b*after > p
                    assert (2*b)*(p//(4*b)) <= p - erased
                    count += 1
    print("Geometric steps at integer endpoints", count)


if __name__ == "__main__":
    for parameters in ((2, 2), (3, 3), (2, 4), (4, 2)):
        check(*parameters)
    depth()
    print("All checks passed.")
