"""Independent finite tests for A path bound for anchored almost-cores.

All arithmetic is integral. Standard library only, Python 3.10+.
"""
from itertools import combinations, product

ROWS = ("01", "02", "13", "03", "12", "23")
STARS = [frozenset(r for r in ROWS if i in r) for i in "0123"]
MATCHINGS = (("01", "23"), ("02", "13"), ("03", "12"))


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def subsets(items):
    for n in range(len(items)+1):
        for row in combinations(sorted(items), n):
            yield frozenset(row)


def incidence():
    # Missing rows of a core point include either a star or a matching.
    for star in STARS:
        for missing in STARS + list(map(frozenset, MATCHINGS)):
            require(star & missing, "core pair covers all rows")
    profiles = 0
    for ext in subsets(ROWS):
        for star in STARS:
            for present in subsets(set(ROWS) - star):
                profiles += 1
                if len(present | ext) == 6:
                    require(star <= ext, "missing necessary star")
    return profiles


def profiles(b, mask=1, counts=(), cap=None):
    """Enumerate all Venn region sizes of P,Q,S up to permutation of points."""
    if cap is None:
        cap = (b, b, b)
    if mask == 8:
        sets = [set(), set(), set()]
        for m, n in enumerate(counts, 1):
            for i in range(3):
                if m & (1 << i):
                    sets[i].update((m, j) for j in range(n))
        yield sets
        return
    used = [i for i in range(3) if mask & (1 << i)]
    for n in range(min(cap[i] for i in used)+1):
        new = tuple(c-n if i in used else c for i, c in enumerate(cap))
        yield from profiles(b, mask+1, counts+(n,), new)


def choices(required, extra, b):
    pool = sorted(extra - required)
    for selected in combinations(pool, min(b-len(required), len(pool))):
        yield required.union(selected)


def path_tests():
    count = transitions = 0
    for b in range(5):
        for p, q, s in profiles(b):
            count += 1
            universe = p | q | s
            # Maximal traces in rows 03,12 dominate smaller replies. The
            # last forbidden set grows monotonically with these traces.
            for x, y in product(choices(p & q, s, b), choices(p & s, q, b)):
                e03, e12 = universe-x, universe-y
                z = (q & e12) | (s & e03)
                require(max(map(len, (x, y, z))) <= b, "budget exceeded")
                require(len(z) <= len(p), "last union")
                edges = dict(zip(ROWS, (p, q, s, e03, e12, universe-z)))
                for star in STARS:
                    require(not set.intersection(*(edges[e] for e in star)), "star")
                transitions += 1
    return count, transitions


def compression():
    # Forbid a transversal of all edges meeting W. Test the implication for
    # every subfamily of the nonempty sets of size at most two on four points.
    ground = set(range(4))
    edges = [s for s in subsets(ground) if 0 < len(s) <= 2]
    count = 0
    for family in subsets_as_lists(edges):
        for w in subsets(ground):
            if len(w) > 2:
                continue
            touched = [e for e in family if e & w]
            degree = max([sum(v in e for e in family) for v in w] or [0])
            require(len(touched) <= 2*degree, "degree count")
            for cover in subsets(ground):
                if all(e & cover for e in touched):
                    require(all(not e & w for e in family if not e & cover), "cover")
                    count += 1
    return count


def subsets_as_lists(items):
    for n in range(len(items)+1):
        yield from combinations(items, n)


def allocate(a, h, c):
    # h = d+s. Use doubled units for distances, fourfold for theta.
    step = 1 if a % 2 else 2
    u = min(range(0, a+1, step), key=lambda x: abs(2*x-a-h))
    parts = (u//2, (u+1)//2, (a-u)//2, (a-u+1)//2)
    require(min(parts) >= 0 and sum(parts) == a, "anchor split")
    theta4 = 3*(a+h)+2*c
    delta2 = abs(2*u-a-h)+2*(a % 2)
    bound = (theta4+delta2+3)//4
    require(4*bound <= theta4+5, "rounding")
    if (a+h) % 4 == (a-h) % 4 == 0:
        require(bound == (theta4+3)//4, "divisibility case")
    # At B = bound the assumed counterexample must admit a partition.
    cost = {r: sum(parts[int(i)] for i in r)+(h if j >= 3 else 0)
            for j, r in enumerate(ROWS)}
    free = [bound-max(cost[i], cost[j]) for i, j in MATCHINGS]
    require(min(free) >= 0 and sum(free) >= bound+c, "T capacity")
    left = bound+c
    for (i, j), size in zip(MATCHINGS, free):
        take = min(size, left)
        require(cost[i]+take <= bound and cost[j]+take <= bound, "row budget")
        left -= take
    require(left == 0, "unassigned core points")
    return bound


def controls():
    # Dropping the mandatory 03 prohibition allows the common point of 01,02.
    p, q, s = {0}, {0}, set()
    correct, = choices(p & q, s, 1)
    reply = {0}
    require(not (reply-correct) & p & q and reply & p & q, "missed star")
    # Omitting the extras leaves two points for the last row with budget one.
    p, q, s = set(), {0}, {1}
    x, = choices(p & q, s, 1)
    y, = choices(p & s, q, 1)
    require(len((q-y) | (s-x)) <= 1 < len((q-(p & s)) | (s-(p & q))), "overload")
    # A ceiling on theta alone is too small for two disjoint singleton edges.
    family = [{0}, {1}]
    tau = min(len(t) for t in subsets({0, 1}) if all(t & e for e in family))
    require(allocate(1, 0, 0) == tau > (3+3)//4, "missing additive term")
    # Hitting just the first touched edge allows a reply meeting W.
    family = [{0, 1}, {0, 2}]
    w = {0}
    def escapes(cover):
        return any(e & w and not e & cover for e in family)
    require(escapes({1}) and not escapes({1, 2}), "incomplete transversal")


def main():
    core = incidence()
    count, transitions = path_tests()
    compressed = compression()
    cases = 0
    for a in range(1, 161):
        for h, c in product(range(a+1), range(8)):
            allocate(a, h, c)
            cases += 1
    require(allocate(24, 4, 0) == 21, "worked example")
    controls()
    print(f"Checked {core} incidence pairs, {count} Venn profiles and {transitions} choices.")
    print(f"Checked {compressed} cover implications and {cases} allocations.")
    print("Confirmed 4 negative controls.")


if __name__ == "__main__":
    main()
