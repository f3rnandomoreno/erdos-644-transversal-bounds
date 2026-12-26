"""Reproduce the finite tables in Seven-edge transversals for paired binary labels."""
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

lines = (7, 25, 97, 42, 82, 76, 52)
assert all(x & y for x, y in product(lines, repeat=2))

def verify(rank, first, second, neutral):
    masks = []
    for slots, split in [(first, 1), (second, 126)]:
        for u, v in slots:
            assert u ^ v == split
            masks += [u, v]
    masks += list(neutral) * 2
    assert all(0 <= m < 128 and any(m & l == l for l in lines) for m in masks)
    assert all(sum(not (m >> i & 1) for m in masks) == rank for i in range(7))
    return len(masks)

assert verify(8, [], [], lines) == 14
A = [(43, 42), (53, 52), (77, 76)]
B = [(121, 7)] * 3
for i, j in product(range(4), repeat=2):
    neutral = [46, 82, 82, 82, 124] + [v for pair in A[i:] + B[j:] for v in pair]
    assert verify(16, 2 * A[:i], 2 * B[:j], neutral) == 34
print("Ranks 8 and 16 OK, all 16 combinations of active counts")

table = [[], [], [7,121,126], [86,125], [7,25,106,116], [52,76,83],
         [7,25,42,76,113,118], [7,25,76,114,116]]
for r, neutral in enumerate(table):
    p = r % 2
    first = [(126,127)] if r == 1 else A[:p]
    cost = verify(r, first, B[:p], neutral)
    assert cost == (0,4,6,8,8,10,12,14)[r]
    assert 4*cost <= 7*r + 4*p + 10
    print("Residual rank", r, "vertices", cost)
