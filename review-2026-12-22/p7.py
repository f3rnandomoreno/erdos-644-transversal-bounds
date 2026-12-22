"""Erdos 644 / 5e55xt. Certificate for P7, m=3, with a failing m=2 control.
Bit j of a column is 1 iff the vertex is absent from edge j (j=0,...,6).
See the proof in the accompanying note. Python 3.10+.
"""
from collections import Counter
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O")

points = [1<<i for i in range(7)]
triples = {t for t in range(128) if t.bit_count()==3}
neighbors = {t:{s for s in triples if s!=t and s&t} for t in triples}

def maximal(chosen, possible, excluded):
    # Bron-Kerbosch without pivoting. Both remaining lists are restricted
    # to common neighbors. A leaf is maximal only when both lists are empty.
    if not possible and not excluded:
        yield frozenset(chosen)
    while possible:
        t=possible.pop()
        yield from maximal(chosen|{t},possible&neighbors[t],excluded&neighbors[t])
        excluded.add(t)

def plane(lines):
    if len(lines)!=7 or any((a&b).bit_count()!=1 for a,b in combinations(lines,2)):
        return False
    assert all(sum(bool(t&p) for t in lines)==3 for p in points)
    # Every mask meeting all lines contains one.
    assert all(any((t&u)==t for t in lines)
               for u in range(128) if all(t&u for t in lines))
    return True

def classify(C):
    if any(sum(bool(t&p) for t in C)<=1 for p in points):
        return "rare"
    if any(all((t&u).bit_count()>=2 for t in C) for u in triples):
        return "majority"
    for p in points:
        miss=[t for t in C if not t&p]
        if len(miss)<=1 or (len(miss)==2 and (miss[0]&miss[1]).bit_count()==2):
            return "centre"
    if plane(C):
        return "plane"
    for u in triples:
        if all((t&u).bit_count()<=1 for t in C) and plane({t for t in C if t&u}|{u}):
            return "extension"
    raise AssertionError(("unclassified",sorted(C)))

def negative():
    # In the analogous m=2 family, these complement columns (X first)
    # give seven actual edges with no transversal of size two.
    columns=[26,26,28,84,49,73,104,39,82,84,73,104,39,39,39]
    edges=[{i for i,t in enumerate(columns) if not t&p} for p in points]
    assert all(len(e)==8 and len(e&set(range(8)))%2 for e in edges)
    assert all(any(i not in e and j not in e for e in edges)
               for i,j in combinations(range(15),2))
    print("Rejected: m=2 parity family, all 105 pairs miss an edge.")

def main():
    found=list(maximal(set(),set(triples),set()))
    assert len(set(found))==len(found)==6127
    for C in found:
        assert all(t&s for t,s in combinations(C,2))
        assert all(any(not t&s for s in C) for t in triples-C)
    counts=Counter(map(classify,found))
    expected=dict(rare=5075,majority=35,centre=777,plane=30,extension=210)
    assert counts==expected
    print("P7: 6127 maximal families |",", ".join(f"{k} {counts[k]}" for k in expected))
    negative()

if __name__=="__main__":
    main()
