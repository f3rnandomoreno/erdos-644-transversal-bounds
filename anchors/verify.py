"""Read witnesses without importing the generator or relying on its choices."""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import copy, json, sys

def require(test, message):
    if not test:
        raise ValueError(message)

def verify(data):
    k = data["k"]
    require(type(k) is int and k > 0 and k%1120 == 0, "rank")
    m = k//10
    blocks = list(combinations("123456",3))
    full = (1 << (2*k))-1
    bits = {t: ((1<<m)-1) << (j*m) for j,t in enumerate(blocks)}
    anchors = {i: sum(v for t,v in bits.items() if i in t) for i in "123456"}
    marked = 0
    for j in range(160):
        count = m//16 + (2 if 1 <= j <= 7 else 0)
        marked |= ((1<<count)-1) << (j*m//8)
    require(marked.bit_count()==k+14 and
            all((marked&v).bit_count()%7==0 for v in bits.values()), "marking")
    obligations = []
    for A in combinations(anchors,4):
        C = sum(v for t,v in bits.items() if set(t) <= set(A))
        for i in A[1:]:
            p = {A[0],i}
            D = sum(v for t,v in bits.items() if set(t)&set(A) in (p,set(A)-p))
            require((C|D).bit_count()*5==4*k, "obligation size")
            obligations.append(C | D)
    require(len(set(obligations))==45, "obligation count")
    for row in anchors.values():
        require(row.bit_count()==k and all(row & z for z in obligations), "anchor")
    valid = [t for t in combinations_with_replacement("123456",6)
             if all(sum(i in b for i in t)==3 for b in blocks)]
    require(valid==[tuple("123456")], "multiplicity")
    def decode(h):
        value = int(h,16)
        require(0 <= value <= full and value.bit_count()==k, "row size or ground")
        require((marked&value).bit_count()%7==1, "residue")
        require(all(value & z for z in obligations), "missed obligation")
        return value
    def failure(rows):
        require(len(rows)==7, "list length")
        # For each point, intersect every row that misses it. This is the
        # exact set of possible second endpoints, including the point itself.
        for point in range(2*k):
            possible = full
            for row in rows:
                if not (row >> point) & 1:
                    possible &= row
            require(not possible, "covering pair exists")
    require(set(data["triples"])=={''.join(t) for t in blocks}, "triple coverage")
    for label, h in data["triples"].items():
        failure([anchors[i] for i in label] + [decode(r) for r in h])
    failure([decode(r) for r in data["free"]])

if __name__ == "__main__":
    data = json.loads(Path(sys.argv[1] if len(sys.argv)>1 else "witnesses.json").read_text())
    verify(data)
    print("k =",data["k"]," 45 obligations, 462 multiplicities, 20 triples + 1 free list passed")
    for mutation in ("size","pair","missing"):
        bad = copy.deepcopy(data)
        if mutation == "size":
            bad["free"][0] = "0x0"
        elif mutation == "pair":
            bad["free"] = [bad["free"][0]] * 7
        else:
            del bad["triples"]["123"]
        try:
            verify(bad)
        except ValueError as exc:
            print("Rejected",mutation,"-",exc)
        else:
            raise SystemExit("Unexpected acceptance")
