"""Check the finite certificates and integer arithmetic for property (8,2)."""

from itertools import combinations, combinations_with_replacement


ROWS = (
    ((1, 0, 3), ("0124", "0357", "1278", "129X", "389X"), 17),
    ((1, 1, 3), ("0125", "1346", "2789", "0347", "3489"), 18),
)


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def parameters(k):
    m = (4 * k + 4) // 5
    return m, m // 2, 2 * m - k - k % 2


def intersection_upper_bound(k, m, s):
    return k - s - (m - s) // 2


def margins(k):
    m, h, threshold = parameters(k)
    return {
        "avoidance selects at least two points": m - 2,
        "M fits in one edge": k - m,
        "initial pair meets the threshold": threshold - (k - m),
        "selected intersection fits in M": m - threshold,
        "fixed block C fits": m - 2 * h,
        "other fixed blocks fit": m - h - threshold // 2,
        "Hall row 1": 3 * m - k - 3 * h,
        "Hall row 2": 2 * m - k - threshold,
        "Hall row 3": 4 * m - 2 * k - 2 * threshold,
        "Hall row 4": 4 * m - 2 * k - 2 * h - threshold // 2,
        "Hall row 5": 5 * m - 4 * k,
        "large-s lower bound": (5 * m) // 2 - 2 * k,
        "large-s upper bound": m + 3 * h + 1 - (5 * m) // 2,
    }


def check_rounding():
    # Adding 10 to k adds 8 to M, 4 to h and 6 to T. Each margin above
    # is affine along a residue class. For fixed s, U and T both gain 6.
    exceptional_residues = {5: (0, 1), 11: (0,)}
    for k in range(2, 12):
        m, _, threshold = parameters(k)
        later = margins(k + 10)
        for label, base in margins(k).items():
            require(0 <= base <= later[label], (k, label, base, later[label]))
        require(threshold % 2 == 0, (k, threshold))
        require(5 * m - 4 * k == k % 5, (k, m))

        # U is nonincreasing in s, so exclusion at s = 2 suffices above 2.
        exceptional = tuple(s for s in range(3)
                            if intersection_upper_bound(k, m, s) > threshold)
        require(exceptional == exceptional_residues.get(k, ()), (k, exceptional))
        require(all(s <= threshold for s in exceptional), (k, exceptional))

    # For 2 ceil(k/j) <= 4k/5, adding 30 to k increases the two sides
    # by 60/j and 24. Check the first k in each residue class.
    for start, j in ((5, 6), (15, 3)):
        for k in range(start, start + 30):
            require(10 * ((k + j - 1) // j) <= 4 * k, (k, j))
    print("Integer margins and exceptional cases verified modulo 10 and 30.")


def check_block_row(sizes, words, expected):
    k = 5
    a, b, s = sizes
    regions = []
    end = 0
    for length in (a, b, s, k - b - s, k - a - s, k - a - b):
        require(length >= 0, (sizes, length))
        regions.append(set(range(end, end + length)))
        end += length
    pa, pb, ps, qa, qb, qs = regions
    edges = (pb | ps | qa, pa | ps | qb, pa | pb | qs)
    require(all(len(edge) == k for edge in edges), (sizes, edges))
    require(not set.intersection(*edges), (sizes, edges))

    blocks = [{10 if point == "X" else int(point) for point in word} for word in words]
    require(len(blocks) == 5 and all(len(block) == 4 for block in blocks), (sizes, blocks))
    require(all(block <= set(range(end)) for block in blocks), (sizes, blocks))
    required = {pair for pair in combinations(range(end), 2)
                if all(edge.intersection(pair) for edge in edges)}
    covered = {pair for block in blocks for pair in combinations(sorted(block), 2)}
    require(len(required) == expected, (sizes, len(required)))
    require(required <= covered, (sizes, "uncovered pairs", sorted(required - covered)))
    print(f"{sizes}: all {expected} two-point transversals covered.")


def check_block_rows():
    k, s = 5, 1
    m, _, threshold = parameters(k)
    upper = intersection_upper_bound(k, m, s)
    shapes = {(s, a, b) for a, b in combinations_with_replacement(range(upper + 1), 2)
              if a + b <= k and (a <= s or a > threshold) and b > threshold}
    require(shapes == {sizes for sizes, _, _ in ROWS}, shapes)
    for row in ROWS:
        check_block_row(*row)


def check_hall():
    # Order the blocks as AL, AR, BL, BR, C. Check Hall directly
    # from the eligible sets, without using the load table.
    eligible = ({0, 1, 4}, {2, 3, 4}, {0, 2}, {1, 3})
    subsets = [(types, set().union(*(eligible[i] for i in types)))
               for size in range(1, 5) for types in combinations(range(4), size)]
    count = 0
    for k in range(2, 31):
        m, h, threshold = parameters(k)
        for a in range(h+1):
            for b in range(h+1):
                for s in range(min(threshold, k-a, k-b)+1):
                    left, right = s//2, s-s//2
                    demand = (k-b-s, k-a-s, k-a-b, k-a-b)
                    free = (m-a-left, m-a-right, m-b-left, m-b-right, m-a-b)
                    require(min(demand+free) >= 0, (k, a, b, s))
                    for types, blocks in subsets:
                        require(sum(demand[i] for i in types) <= sum(free[i] for i in blocks),
                                (k, a, b, s, types))
                    count += 1
    print(f"Hall tests: {len(subsets)*count} inequalities on {count} profiles.")


def check_changes():
    for (sizes, words, expected), wrong in zip(ROWS, ("0126", "0127")):
        try:
            check_block_row(sizes, (wrong, *words[1:]), expected)
        except AssertionError as error:
            require(error.args[0][1] == "uncovered pairs", error)
            print("Detected a changed block:", error.args[0])
        else:
            raise AssertionError(("missed mutation", sizes, wrong))


def transversal_number(edges):
    vertices = sorted(set().union(*edges))
    for size in range(len(edges) + 1):
        if any(all(edge.intersection(points) for edge in edges)
               for points in combinations(vertices, size)):
            return size
    raise ValueError("Every edge must be nonempty")


def local_test(edges, sizes):
    return all(transversal_number(subfamily) <= 2
               for size in sizes for subfamily in combinations(edges, size))


def check_convention_examples():
    singletons = [{0}, {1}, {2}]
    require(transversal_number(singletons[:2]) == 2, "two singletons")
    require(local_test(singletons[:2], range(1, 9)), "two singletons satisfy P_8")
    require(not local_test(singletons, range(1, 9)), "three singletons fail P_8")

    disjoint_edges = [set(range(2 * i, 2 * i + 2)) for i in range(7)]
    require(transversal_number(disjoint_edges) == 7, "seven disjoint edges")
    require(local_test(disjoint_edges, (8,)), "vacuous eight-edge test")
    require(not local_test(disjoint_edges, range(1, 9)), "at-most-eight test")
    print("Singleton and seven-disjoint-edge examples verified.")


if __name__ == "__main__":
    check_rounding()
    check_block_rows()
    check_hall()
    check_convention_examples()
    check_changes()
