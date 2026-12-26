"""Cross-check by exhaustive Fano-supported multiset enumeration, 4n-7k <= 4."""
from itertools import combinations, combinations_with_replacement
from collections import Counter
F = [sum(1 << (int(i)-1) for i in L) for L in ('123','145','167','246','257','347','356')]
R = [1<<i for i in range(7)]
extras=[t for t in range(1,128) if t.bit_count()>3 and any(t&l==l for l in F)]
def options(budget,start=0):
    if not budget: yield ();return
    for i in range(start,len(extras)):
        x=extras[i]; cost=x.bit_count()-3
        if cost<=budget:
            for tail in options(budget-cost,i):
                yield (x,)+tail
def inventory(k,n):
    count=0; pairs=set(); triples=set(); exceptional=set()
    for chosen in options(4*n-7*k):
        r=[n-k-sum(bool(t&i) for t in chosen) for i in R]
        w=[sum(q for i,q in zip(R,r) if i&l)-(n-len(chosen)) for l in F]
        if any(z<0 or z%2 for z in w): continue
        occ=Counter(chosen)
        for l,z in zip(F,w):
            if z:occ[l]=z//2
        assert sum(occ.values())==n
        assert all(sum(v for t,v in occ.items() if not t&i)==k for i in R)
        count+=1
        overlaps={(i,j):sum(v for t,v in occ.items() if not t&(i|j)) for i,j in combinations(R,2)}
        pairs.update(overlaps.values())
        for a,b,c in combinations(R,3):
            if any(not (a|b|c)&t for t in occ): continue
            q=tuple(sorted([overlaps[a,b],overlaps[b,c],overlaps[a,c]]))
            (triples if a|b|c in F else exceptional).add(q)
    return count,pairs,triples,exceptional
def check(k,n):
    h=2*n-3*k; D=4*n-7*k; e=k%2
    xp=set(range(k-h,h-e+1)) if D>=3*e else set()
    xt={p for p in combinations_with_replacement(range(k+1),3)
        if p[1]+p[2]<=k and sum(p)>=3*k-n and D>=3*e and sum(p)>=2*k-h and p[2]<=h-e}
    xe=set()
    if 6*n==11*k:
        m=k//6
        xe={tuple(2*m+i for i in t) for t in combinations_with_replacement(range(m+1),3) if sum(t)==m}
    cnt,pairs,triples,exceptions=inventory(k,n)
    assert (pairs,triples,exceptions)==(xp,xt,xe), (k,n,pairs^xp,triples^xt,exceptions^xe)
    print(k,n,D,cnt,len(pairs),len(triples),sorted(exceptions))
print("k n D multisets pair_sizes ordinary_profiles exceptional_profiles")
for k in range(1,13):
    for n in range((7*k+3)//4,11*k//6+1):
        check(k,n)
