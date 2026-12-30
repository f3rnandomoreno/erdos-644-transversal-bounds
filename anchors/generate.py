"""Deterministic witness generator. Point 0 is the least significant bit."""
import json, sys
from itertools import combinations
from pathlib import Path

def build(k):
    if k <= 0 or k % 1120:
        raise ValueError("positive multiple of 1120 required")
    m = k//10
    size = m//8
    groups = {frozenset(t): set(range(j*m,(j+1)*m))
              for j,t in enumerate(combinations(range(1,7),3))}
    ground = set(range(2*k))
    marked = {z for z in ground if z % size < size//2 +
              2*int(size <= z < m)}
    def encode(row):
        return hex(sum(1 << x for x in row))
    def select(available):
        fixed = {min(b & available) for b in groups.values() if b & available}
        take = k-len(fixed)
        red = sorted((available-fixed) & marked)
        blue = sorted(available-fixed-marked)
        start = max(0,take-len(blue))
        n = start + (1-len(fixed & marked)-start) % 7
        if n > min(take,len(red)):
            raise ValueError("insufficient room")
        return fixed | set(red[:n]) | set(blue[:take-n])
    triples = {}
    for t in groups:
        parts = [b for v,b in groups.items() if len(v&t)==2]
        P = set.union(*parts)
        X = {min(b-marked) for b in parts} | {min(P & marked)}
        X.update(sorted(P-X-marked)[:m-len(X)])
        singles = set.union(*(b for v,b in groups.items() if len(v&t)==1))
        rows = [encode(singles | X)]
        for i in sorted(t):
            avoid = X | groups[t] | set.union(*(b for v,b in groups.items()
                                                if v&t in ({i}, t-{i})))
            rows.append(encode(select(ground-avoid)))
        triples[''.join(map(str,sorted(t)))] = rows
    free = [encode({z for z in ground if (a & ((z//size)%8)).bit_count()%2})
            for a in range(1,8)]
    return dict(k=k,triples=triples,free=free)

if __name__ == "__main__":
    result = build(int(sys.argv[2]) if len(sys.argv)>2 else 1120)
    Path(sys.argv[1]).write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
