"""Independent finite tests of the three-colour lemma in seven.tex.

Use integer point counts. Enumerate all ordered triples of double sizes
and all traces inside the union for k up to 6. The fourth edge may have
unused points outside. For each admissible input, build actual blocks and
check them against every pair of points. These are tests of a general proof.
"""
from itertools import combinations, product


INDEX = range(3)


def need(test, *args):
    if not test:
        raise AssertionError(args)


def cut_values(k, m, p, q, h, a):
    """Return left minus right in the seven tests."""
    size = sum(p) + sum(q)
    s = sum(h) + sum(a)
    cut = 2*m - k
    first = [s - 3*m + size]
    second = [2*h[i] + sum(a) - a[i] - cut for i in INDEX]
    third = [s + sum(h) - 2*h[i] + a[i] + q[i] - 2*cut for i in INDEX]
    return first + second + third


def distribute(q, demands):
    """Find a matching by augmenting paths. Fill leftover units last."""
    supply = [(i, u) for i in INDEX for u in range(q[i])]
    dest = {}

    def add(i, seen):
        for unit in supply:
            if unit[0] == i or unit in seen:
                continue
            seen.add(unit)
            if unit not in dest or add(dest[unit], seen):
                dest[unit] = i
                return True
        return False

    for i, count in enumerate(demands):
        for _ in range(count):
            need(add(i, set()), "matching", q, demands)
    result = [[0]*3 for _ in INDEX]
    for unit in supply:
        i = unit[0]
        result[i][dest.get(unit, (i+1) % 3)] += 1
    return result


def build(m, p, q, h, a):
    size = sum(p) + sum(q)
    lam = size - 2*m
    need(lam >= -1)
    b = [p[i] - 2*h[i] - sum(a) + a[i] for i in INDEX]
    demand = [max(0, lam-bi) for bi in b]
    need(sum(demand) <= sum(q))
    need(all(demand[i] <= sum(q)-q[i] for i in INDEX))
    r = distribute(q, demand)
    # Anchor bits 0..2 are the triple, bit 3 is H.
    rows = []
    for i in INDEX:
        j, l = (i+1) % 3, (i+2) % 3
        for u in range(p[i]):
            rows.append(((7 ^ (1 << i)) | (8 if u < h[i] else 0), i))
        offset = r[i][j] - a[i]
        for u in range(q[i]):
            touched = u < a[i]
            send_j = u < -offset if touched else u - a[i] < offset
            rows.append(((1 << i) | (8 if touched else 0), j if send_j else l))

    balances = [0]*3
    for anchor, color in rows:
        balances[color] += -1 if anchor & 8 else 1
    for i in INDEX:
        need(balances[i] == b[i] + sum(row[i] for row in r), i, rows)
        need(balances[i] >= lam, balances)
    extra = [(bi-lam)//2 for bi in balances]
    assignments = []
    for anchor, color in rows:
        marked = bool(anchor & 8)
        if not marked and extra[color]:
            marked = True
            extra[color] -= 1
        block = 1 << color
        assignments.append((anchor, 7 ^ block if marked else block))
    need(not any(extra), "too few unmarked points")
    return assignments


def check(rows, k, m):
    sizes = [sum(bool(anchor & (1 << i)) for anchor, _ in rows) for i in INDEX]
    need(sizes == [k]*3, "rank", sizes)
    loads = [sum(bool(block & (1 << i)) for _, block in rows) for i in INDEX]
    need(max(loads) <= m, "capacity", loads)
    total = 0
    for (a, u), (b, v) in combinations(rows, 2):
        if (a | b) == 15:
            need(u & v, "lost pair", a, b, u, v)
            total += 1
    return total, sum(load == m for load in loads)


def main():
    profiles = passed = pairs = 0
    parity = [0, 0]
    equalities = [0]*7
    full = [0]*4
    sentinel = None
    for k in range(1, 7):
        for p in product(range(k+1), repeat=3):
            q = tuple(k-sum(p)+pi for pi in p)
            if min(q) < 0:
                continue
            size = sum(p) + sum(q)
            for traces in product(*(range(d+1) for d in p+q)):
                if sum(traces) > k:
                    continue
                profiles += 1
                h, a = traces[:3], traces[3:]
                # If 2m < k then at least one of the second tests fails.
                for m in range((k+1)//2, (size+1)//2+1):
                    tests = cut_values(k, m, p, q, h, a)
                    if max(tests) > 0:
                        continue
                    rows = build(m, p, q, h, a)
                    n, tight = check(rows, k, m)
                    passed += 1
                    pairs += n
                    full[tight] += 1
                    parity[size % 2] += 1
                    for i, val in enumerate(tests):
                        equalities[i] += val == 0
                    if sentinel is None and n:
                        sentinel = (rows, k, m)
    need(all(parity) and all(equalities) and full[3] and sentinel, "coverage")
    print(f"k=1..6: {profiles} trace profiles, {passed} assignments, {pairs} pairs.")
    print("Even and odd union sizes:", *parity)
    print("Tight cases of each cut:", *equalities)
    print("Cases with all three blocks full:", full[3])

    rows, k, m = sentinel
    for i, j in combinations(range(len(rows)), 2):
        if (rows[i][0] | rows[j][0]) == 15:
            break
    damaged = rows.copy()
    damaged[i] = (rows[i][0], 0)
    try:
        check(damaged, k, m)
    except AssertionError as error:
        need(error.args[0][0] == "lost pair", error)
        print("Detected a deleted point assignment.")
    else:
        raise AssertionError("Mutation went undetected")


if __name__ == "__main__":
    main()
