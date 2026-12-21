"""Independent finite checks for 'Mean intersections and fractional transversals'.

Run python -I -B energy_checks.py using the Python standard library.
The checks cover the placements of pairs, some scalar estimates and the
polynomial identities. The analytic proof, including the compactness
argument, is in energy.pdf and does not rely on this program.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod


def require(test, detail):
    if not test:
        raise ValueError(detail)


def atoms(rows):
    for bits in product((False, True), repeat=len(rows)):
        yield frozenset(a for a, yes in zip(rows, bits) if yes)


def mask(*query_memberships):
    """Bit i records the point in query i. Return a tuple of allowed masks."""
    return (sum(1 << i for i, member in enumerate(query_memberships) if member),)


def test_rows(name, universe, allowed, assignment, target=None):
    """An allocation for each endpoint must share a query with every partner."""
    types = [p for p in atoms(universe) if allowed(p)]
    targets = set(target or universe)
    pairs = allocations = 0
    for p, q in combinations_with_replacement(types, 2):
        if not targets <= p | q:
            continue
        pairs += 1
        left, right = assignment(p), assignment(q)
        require(left and right, (name, p, q, "no placement"))
        for l, r in product(left, right):
            require(l & r, (name, p, q, l, r))
            allocations += 1
    require(allocations, (name, "vacuous"))
    return pairs, allocations


def four_types(p):
    return "G" not in p or len(p & set("ACZ")) <= 1


def four_queries(p, mode):
    # X = AC. In the two-overflow case AZ and CZ overflow.
    x, az, cz = (set(t) <= p for t in ("AC", "AZ", "CZ"))
    if "G" not in p:
        return {
            "none": mask(az, cz, x),
            "two": mask(az, cz, az or cz or x),
            "one": mask(az or cz, x, x),
            "move": mask(az or cz, x or az, x),
        }[mode]
    if not p & set("ACZ"):
        return (4,) if mode == "two" else (1, 2, 4)
    if mode == "none":
        return (1 if "C" in p else 2 if "A" in p else 4,)
    if mode == "two":
        return (1, 4) if "C" in p else (2, 4) if "A" in p else (4,)
    if "Z" in p:
        return (2, 4)
    return (1, 2) if "C" in p and mode == "move" else (1,)


def product_types(p):
    triple = set("BDE") <= p
    if triple and p & set("AF"):
        return False
    return not (set("AF") <= p and p & set("BDE"))


def place_products(p, pattern):
    # None means that V2 does not fit in the first block.
    labels = "BDE"
    trace = p & set(labels)
    if len(trace) == 3 or set("AF") <= p:
        return (1,)
    if "A" in p and trace:
        if pattern is None:
            return (2,)
        if len(trace) == 2:
            return (3,)
        return (pattern[labels.index(next(iter(trace)))],)
    if "F" in p:
        if pattern is None:
            return (2,)
        if len(trace) == 2:
            i = next(i for i, g in enumerate(labels) if g not in trace)
            return tuple(b for b in (1, 2) if pattern[i] & b)
        return (1, 2)
    return (0,)


def shifted_column(p):
    # X with GZ, L_Z with AG, AZ copied in the third, CG split.
    x, az, cz = (set(t) <= p for t in ("AC", "AZ", "CZ"))
    if "G" not in p:
        return mask(x, az or cz, az)
    if "C" in p:
        return (2, 4)
    if "A" in p:
        return (2,)
    if "Z" in p:
        return (1,)
    return (1, 2, 4)


def two_responses_allowed(p):
    if not four_types(p):
        return False
    if "F" in p and "Z" in p and p & set("AC"):
        return False
    return not (set("FG") <= p and "Z" not in p)


def two_responses(p):
    if set("GZ") <= p and "F" not in p:
        return (1, 2)
    return mask(set("AC") <= p or set("FGZ") <= p, set("ACF") <= p)


def column(p):
    return mask(
        set("AC") <= p or set("GEZ") <= p,
        ("Z" in p and p & set("AC")) or ("G" in p and "Z" not in p),
    )


def long_case(p):
    if set("GB") <= p and "D" not in p:
        return (1, 2)
    return mask(
        set("AC") <= p or set("GBD") <= p,
        ("B" in p and p & set("AC")) or set("ACD") <= p
        or ("G" in p and "B" not in p),
    )


def six_flags(p):
    a, c, b, d, e, f = (s in p for s in "ACBDEF")
    x, y = a and c, b and d
    cross = (a or c) and (b or d)
    k = y and e
    allowed = not ((e and (x or cross)) or (f and (k or cross or (a and e))))
    return allowed, cross, k, x and f, e and f


def six(p, omit=None, damage=None):
    _, cross, k, xf, ef = six_flags(p)
    if omit is None:
        regions = [cross, k, xf, ef]
        if damage is not None:
            regions[damage] = False
        return mask(any(regions))
    if omit == "C":
        base = mask(cross or k or set("AF") <= p,
                    cross or set("BDF") <= p
                    or set("AE") <= p)
    else:
        base = mask(cross or k or set("CF") <= p,
                    cross or (set("BD") <= p and not k) or set("CE") <= p)
    # EF is freely split except for CEF in the final test, already in both.
    return (1, 2) if ef and not base[0] else base


def incidence_checks():
    tests = []
    for mode in ("none", "two", "one", "move"):
        tests.append(test_rows(mode, "ACZG", four_types,
                               lambda p: four_queries(p, mode)))
    # An over-test permits multiple splits even though a single split suffices.
    for pattern in [None, *product((1, 2, 3), repeat=3)]:
        tests.append(test_rows("products", "ABDEF", product_types,
                               lambda p: place_products(p, pattern)))
    # The fixed U_E placement is pattern (3,3,2) in the preceding loop.
    tests.append(test_rows("shift", "ACZG", four_types, shifted_column))
    tests.append(test_rows("successive", "ACZGF",
                           two_responses_allowed, two_responses))
    tests.append(test_rows("column", "ACZEG",
                           lambda p: four_types(p) and not set("EAC") <= p, column))
    tests.append(test_rows("large", "ACBDG",
                           lambda p: "G" not in p or len(p & set("ACB")) <= 1,
                           long_case))

    def admissible(p):
        return six_flags(p)[0]

    rows = "ACBDEF"
    require(sum(map(admissible, atoms(rows))) == 33, "six-row types")
    for omit in (None, "C", "A"):
        tests.append(test_rows("six", rows, admissible, lambda p: six(p, omit),
                               rows.replace(omit or "-", "")))
    rejected = 0
    for damage in range(4):
        try:
            test_rows("mutation", rows, admissible, lambda p: six(p, damage=damage))
        except ValueError as exc:
            detail = exc.args[0]
            require(len(detail) == 5 and detail[0] == "mutation", exc)
            rejected += 1
        else:
            raise ValueError(("missed deletion", damage))
    # The third test would miss the transversal with types BD and CEF
    # if Y minus K were replaced by FY. The other test must exclude AEF.
    p, q = map(frozenset, ("BD", "CEF"))
    require(admissible(p) and admissible(q) and set("BCDEF") <= p | q, (p, q))
    require(six(p, "A") == (2,) and six(q, "A") == (3,), "Y minus K")
    require("F" not in p and not admissible(frozenset("AEF")), "F exclusions")
    print("Covers:", len(tests), "pairs:", sum(t[0] for t in tests),
          "placements:", sum(t[1] for t in tests))
    print("Missing regions detected:", rejected)


def exponential_checks():
    # Bound the remainder from degree 8 by a geometric series.
    def bounds(a):
        if a < 0:
            lo, hi = bounds(-a)
            return 1 / hi, 1 / lo
        require(0 < a <= Q(5, 8), a)
        first = sum(a**j / factorial(j) for j in range(8))
        tail = a**8 / factorial(8) / (1 - a / 9)
        return first, first + tail

    for a, bound in [(Q(1, 12), 2), (Q(1, 6), Q(6, 5)), (Q(1, 3), Q(36, 25)),
                     (Q(5, 12), Q(8, 5)), (-Q(5, 12), Q(2, 3))]:
        lo, hi = bounds(a)
        require(lo < hi < bound, (a, lo, hi))
    for a in map(Q, ("1/12", "1/6", "1/3", "5/12", "3/8", "5/8")):
        lo, hi = bounds(a)
        require(hi < lo + 2 * a**8 / factorial(8), "geometric tail")
    require(bounds(Q(3, 8))[1] < Q(3, 2), "upper coefficient")
    require(bounds(-Q(5, 8))[0] > Q(1, 2), "lower coefficient")
    require(bounds(-Q(5, 12))[1] < Q(33, 50), "small s")
    require(Q(2, 3) - Q(33, 50) > Q(1, 200), "low potential")
    require(Q(1, 8) * (1 - 1 / (1 + Q(1, 16))) == Q(1, 136), "large z")
    require(bounds(Q(5, 12))[1] + bounds(-Q(5, 12))[1] < Q(11, 5), "cosh")
    require(Q(11, 5) < Q(299, 120), "opposite contacts")
    require((1 + Q(8, 5))**2 < 7 < Q(299, 12), "single and adjacent")
    require(Q(7, 2)*Q(64, 25) == Q(224, 25) < Q(300, 25), "four weak")
    require(4 / (1 + Q(1, 3600)) == Q(14400, 3601), "fractional bound")


def weighted_checks():
    # Degrees at most 2 in k and 1 in P after clearing the cancellation.
    for k, P in product(map(Q, (1, 2, 3)), map(Q, (0, 1))):
        H = Q(5, 12)
        p = Q(2, 3) + 2*k*(H-1) + k*k*(Q(3, 2) - 2*H)
        require(p == Q(5, 32) + Q(2, 3)*(k-Q(7, 8))**2, p)
        h = Q(5, 6) - P/3
        require(h + P == Q(5, 2) - 2*h, h)
        g = Q(2, 3) + 2*k*(h-1) + k*k*(h+P-1)
        require(g == Q(2, 3)-k/3-k*k/6 + Q(2, 3)*P*k*(k-1), g)
        lower = g - Q(2, 3)*(P-4*(1-1/k))*k*(k-1)
        require(lower == Q(11, 90) + Q(5, 2)*(k-Q(17, 15))**2, lower)
    require(Q(3, 2)-Q(13, 15) > Q(1, 10), "weak side")
    require(Q(5, 6)-Q(11, 15) == Q(1, 10), "weak side, large w")
    require(Q(2, 3)*Q(5, 8)-Q(3, 8) == Q(1, 24), "adjacent")
    coefficients = []
    for r, z in product((Q(1), Q(8, 5)), repeat=2):
        c = (r+z)/2 - (r+1)*(z-1)
        coefficients.append(c)
        require(c - (z-1)/2 == (Q(3, 2)-z)*(r+1), (r, z))
    require(min(coefficients) == Q(1, 25), coefficients)
    require(2*(Q(3, 2)-Q(36, 25)) == Q(3, 25), "positive H")
    opposite = (("AB", "CD"), ("AC", "BD"), ("AD", "BC"))

    def n_vertices(signs):
        return len(set("".join(pair[s] for pair, s in zip(opposite, signs))))

    for signs in product(range(2), repeat=3):
        for j in range(3):
            inv = list(signs)
            inv[j] ^= 1
            require({n_vertices(inv), n_vertices(signs)} == {3, 4}, signs)
    print("Exponential bounds, polynomial identities and tetrahedron checked.")


def extension_checks():
    """Test the set operations separately, without assuming these inputs have P7."""
    short = [p for p in atoms("ABCD") if p]
    extended = {
        a: [a | frozenset((a, i, j) for j in range(4-len(a))) for i in range(4)]
        for a in short
    }
    compared = 0
    for rows in combinations_with_replacement(short, 4):
        new = [extended[a][i] for i, a in enumerate(rows)]
        require(all(len(b) == 4 for b in new), "uniformized rank")
        for size in (2, 3):
            for ids in combinations(range(4), size):
                common = frozenset.intersection(*(rows[i] for i in ids))
                padded = frozenset.intersection(*(new[i] for i in ids))
                require(common == padded, ("intersection", rows, ids))
                compared += 1
    # Reusing a private extension can change the diagonal contact.
    a = frozenset("AB")
    require(len(extended[a][0] & extended[a][0]) > len(a), "repeated row")
    ranks = 0
    for k in range(1, 257):
        for tau in range(3*((k+3)//4)+1, 2*k+1):
            m = (tau-1)//3
            require(k <= 4*m and 3*m < tau <= 3*m+3, ("rank", k, tau))
            ranks += 1
    print("Extension intersections:", compared, "rank choices:", ranks)


def packing_checks():
    """Round exact inputs with nonuniform edges, including zero and dummy entries."""
    rate = Q(3, 4)*(1+Q(1, 3600))/4
    require(rate == Q(3601, 19200), rate)
    w = Q(3, 5)
    require(1-(1-w)*rate == Q(44399, 48000) < Q(37, 40), rate)
    require(Q(21, 20)**2 * Q(37, 40)**8 < w, "explicit packing")
    require(Q(53, 50)**2 * (1-(1-w)*rate)**8 > w, "oversized base")

    # For rank <=4 the fifth coordinate does not belong to an edge.
    all_edges = [frozenset(i for i in range(4) if j & (1 << i)) for j in range(1, 16)]
    def phi(x, centers):
        return sum(prod(1-(1-w)*x[i] for i in a) for a in centers)

    rounded = moves = quadratic = 0
    for d, minimum in product((0, 1, 2), range(1, 5)):
        edges = [a for a in all_edges if len(a) >= minimum]
        centers = []
        for b in sorted(edges, key=len):
            if all(len(a-b) > d for a in centers):
                centers.append(b)
        require(all(len(a-b) > d for a, b in product(centers, repeat=2)
                    if a != b), "two directions")
        require(all(any(len(a-b) <= d for a in centers) for b in edges), "net")
        for numerators in product(range(5), repeat=5):
            if sum(numerators) != 12:
                continue
            x = [Q(n, 4) for n in numerators]
            start = phi(x, centers)
            while any(0 < z < 1 for z in x):
                i, j = [i for i, z in enumerate(x) if 0 < z < 1][:2]
                endpoints = []
                for t in (max(-x[i], x[j]-1), min(1-x[i], x[j])):
                    y = x.copy()
                    y[i] += t
                    y[j] -= t
                    endpoints.append((phi(y, centers), y))
                best, y = min(endpoints)
                if any({i, j} <= a for a in centers):
                    quadratic += 1
                    require(best < phi(x, centers), ("strict concavity", x, centers))
                require(best <= phi(x, centers), ("step", x, centers))
                x = y
                moves += 1
            query = {i for i, v in enumerate(x) if v}
            require(len(query) == 3 and sum(w**len(a & query) for a in centers)
                    <= start, ("rounding", x, centers))
            rounded += 1
    require(0 < quadratic < moves, "need affine and strictly concave cases")
    print("Rounding vectors:", rounded, "swaps:", moves, "quadratic:", quadratic)


if __name__ == "__main__":
    incidence_checks()
    exponential_checks()
    weighted_checks()
    extension_checks()
    packing_checks()
