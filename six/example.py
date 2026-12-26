"""Recompute all covering pairs in the example of Proposition 3."""
from itertools import combinations, product


def covered_pairs(positions):
    return [(x, y) for x, y in combinations(positions, 2)
            if positions[x] | positions[y] == set().union(*positions.values())]


def verify(m):
    left, right = set(range(3)), set(range(3, 6))
    types = [left, right] + [set(ab) for ab in product(left, right)]
    masks = {j * m + v: s for j, s in enumerate(types) for v in range(m)}
    edges = [{x for x, s in masks.items() if i in s} for i in range(6)]
    assert len({frozenset(e) for e in edges}) == 6
    assert all(len(e) == 4*m for e in edges)
    assert not set.intersection(*edges)
    pairs = covered_pairs(masks)
    assert pairs and len(set().union(*pairs)) == 2*m
    for i in range(6):
        retained = {x: s - {i} for x, s in masks.items()}
        active = set().union(*covered_pairs(retained))
        cost = []
        for vs in (active, set(masks)):
            a, c = (sum(len(retained[x]) == d for x in vs) for d in (3, 2))
            cost.append(a + (c+1)//2)
        assert cost == [m+(m+1)//2, m+(7*m+1)//2]
        assert min(cost[1], 2*m)-cost[0] == m//2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for size in range(1, 17):
        verify(size)
    print("16 examples and 96 deletions verified.")
