"""Exact checks for Two adaptive queries for seven-edge transversals.

The witness table lives in narrow.tex. Reconstruct the incidence system and
move actual masses between labels, independently of the load formulas.
Run with Python 3.10+ and the standard library. No optimizer is required.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil
from pathlib import Path
import re

T = 787
ALL = 7  # bit mask for the full three-element set, not a Fano label
SINGLES = (1, 2, 4)
LABELS = set(range(7))
ASSIGNED = [{p for p in LABELS if p & bit} for bit in SINGLES]
FREE = [{0, bit, ALL ^ bit} for bit in SINGLES] + [set(SINGLES)]
LINES = ASSIGNED + FREE
BRANCHES = ((287, 301, 60, 88), (361, 375, 0, 28))


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def incidence():
    require(all(len(line) == 3 for line in LINES), "line sizes")
    for p, q in combinations(LABELS, 2):
        require(sum({p, q} <= line for line in LINES) == 1, (p, q))
    for line, other in combinations(LINES, 2):
        require(len(line & other) == 1, "fixed comparison")


def pair(j):
    e = max(0, 2*j - 662)
    # Index masks of original regions and labels after the equal splits.
    rows = {0: {0: F(125+j, 2), 1: F(125+j, 2)},
            2: {2: F(875-j, 2), 3: F(875-j, 2)},
            4: {4: F(875-j, 2), 5: F(875-j, 2)},
            6: {6: j-e, 2: F(e, 2), 3: F(e, 2)}}
    for mask, part in rows.items():
        for label, amount in part.items():
            require(amount >= 0 and label & 6 & ~mask == 0, "pair label")
    require(sum(sum(row.values()) for row in rows.values()) == 1875, "pair sum")
    for line in [ASSIGNED[0]] + FREE:
        load = sum(row.get(p, 0) for row in rows.values() for p in line)
        require(load <= T, (j, load))


def query(x):
    if x <= 301:
        return (228, 273, 286, 0)
    b = F(x-361, 2)
    return (250+b, 251-b, 236-b, 50+b)


def corners(lo, hi):
    # Extremes of two independent splits at either endpoint of the r range.
    result = set()
    for r, i, j in product((lo, hi), (0, 2), (1, 3)):
        o = [0]*4
        o[i], o[j] = r, 88-r
        result.add(tuple(o))
    return result


def decode(cell):
    if cell == "-":
        return []
    moves = []
    for item in cell.split(r"\,"):
        m = re.fullmatch(r"\\(D|V)\{([123]+)\}\{(\d+)\}", item)
        require(m is not None, item)
        kind, indices, amount = m.groups()
        bits = [SINGLES[int(i)-1] for i in indices]
        if kind == "D":
            i, j = bits
            moves.append((ALL ^ i, j, int(amount)))
        else:
            i, = bits
            moves.append((i, 0, int(amount)))
    return moves


def read_table(source):
    table = {}
    endpoints = None
    for line in source.splitlines():
        if line.startswith(r"\textbf{") and r"\quad $o$" in line:
            endpoints = tuple(map(int, re.findall(r"\$x=(\d+)\$", line)))
        if not line.startswith(r"\entry{"):
            continue
        require(endpoints in [(287, 301), (361, 375)], "column headings")
        groups = re.fullmatch(r"\\entry\{([\d,]+)\}\{(.*?)\}\{([-\\].*)\}", line)
        require(groups is not None, "table format")
        raw, cell1, cell2 = groups.groups()
        o = tuple(map(int, raw.split(",")))
        for x, cell in zip(endpoints, (cell1, cell2)):
            require((x, o) not in table, "duplicate witness")
            table[x, o] = decode(cell)
    return table


def witness(x, o, moves):
    q = query(x)
    regions = (125+x, 875-x, 875-x, x)
    require(min(q) >= 0 and sum(q) == T, "query size")
    # Old masks correspond to W,Y,Z,X. New complement uses bit 1.
    atoms = {}
    for mask, total, ask, extra in zip((0, 4, 2, 6), regions, q, o):
        atoms[mask | 1] = ask + extra
        atoms[mask] = total - ask - extra
    require(min(atoms.values()) >= 0 and sum(atoms.values()) == 1875, "atoms")
    for bit in SINGLES:
        require(sum(n for m, n in atoms.items() if m & bit) == 875, "complement")
    remaining = atoms.copy()
    labels = [atoms[i] for i in range(7)]
    for src, dst, amount in moves:
        require(src in LABELS and dst in LABELS and dst & ~src == 0, "illegal move")
        remaining[src] -= amount
        require(remaining[src] >= 0 and amount >= 0, "move exceeds atom")
        labels[src] -= amount
        labels[dst] += amount
    # Allocate the triple region to the three double labels greedily.
    rest = atoms[ALL]
    for bit, line in zip(SINGLES, FREE[:3]):
        room = T - sum(labels[p] for p in line)
        require(room >= 0, (x, o, "overload"))
        amount = min(rest, room)
        labels[ALL ^ bit] += amount
        rest -= amount
    require(rest == 0 and sum(labels) == 1875, "unfinished triple")
    require(all(sum(labels[p] for p in line) <= T for line in FREE), (x, o, "load"))


def verify(source):
    incidence()
    # Protect the convention for Y and Z and the two queries in the text.
    for phrase in (r"only $C_3$, only $C_2$, and both.",
                   r"287 units inside $C_3$ and 500 outside it.",
                   r"$(228,273,286,0)$", r"$(250+b,251-b,236-b,50+b)$",
                   r"$b=(x-361)/2$"):
        require(phrase in source, "prescription or region order changed")
    # These are both endpoints and the only breakpoint of the pair formula.
    for j in (301, 331, 361):
        pair(j)
    require(287+500 == T and 287+88 == 375 and 301 <= 361, "first query")
    expected = set()
    for left, right, low, high in BRANCHES:
        for x in (left, right):
            q = query(x)
            require(all(0 <= a <= b for a, b in zip(q, (125+x, 875-x, 875-x, x))),
                    "region capacity")
            pair_range = (0, low) if left == 287 else (high, 88)
            for r in pair_range:
                require(301 <= 875-q[0]-q[2]-r <= 361, "discard branch")
            expected.update((x, o) for o in corners(low, high))
    table = read_table(source)
    require(len(expected) == 24 and set(table) == expected, "coverage")
    for (x, o), moves in table.items():
        witness(x, o, moves)


def main():
    source = Path(__file__).with_name("narrow.tex").read_text(encoding="utf-8")
    verify(source)
    # Test coverage, a wrong move, an overload, and a swap of two regions.
    row = next(line for line in source.splitlines() if line.startswith(r"\entry{"))
    for before, after in [(row, ""), (r"\D{31}{26}", r"\D{33}{26}"),
                          (r"\V{3}{56}", r"\V{3}{55}"),
                          ("only $C_3$, only $C_2$", "only $C_2$, only $C_3$")]:
        require(before in source, before)
        try:
            verify(source.replace(before, after, 1))
        except ValueError:
            continue
        raise RuntimeError("alteration accepted")
    # Check every residue of k in the four endpoint prescriptions.
    for k in range(1, 1001):
        for x in (287, 301, 361, 375):
            require(sum(ceil(F(k*v, 1000)) for v in query(x)) <= ceil(F(T*k, 1000))+3,
                    "integer budget")
    print("Verified 21 label pairs, 3 pair breakpoints, 24 witnesses and 4000 rounding tests.")
    print("Rejected 4 deliberate changes.")


if __name__ == "__main__":
    main()
