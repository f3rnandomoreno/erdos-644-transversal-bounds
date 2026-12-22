"""Erdos 644 / 5e55xt. The family has 323344 edges; the law uses 22.
The separate p7.py certifies the local transversal hypothesis. Python 3.10+.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O")

X = set(range(12))
Y = set(range(12,22))
S = {0,1,2,4,7}
T = {0,2,4,6,8}

def shift(B,i):
    return {(v+i)%12 for v in B}

def J(start,count):
    return {12+(start+j)%10 for j in range(count)}

def atoms():
    for i in range(12):
        yield (X-shift(S,i)) | J(5*i,5)
    for i in range(5):
        yield (X-shift(T,i)) | J(2*i+1,5)
        yield shift(T,i) | J(2*i,7)

def edge(e):
    return e<=X|Y and len(e)==12 and len(e&X)%2==1

def tau():
    # Y hits every edge. Every 13-set contains a 12-edge.
    assert not edge(X) and len(Y)==10
    total=0
    for U in combinations(range(22),13):
        A=set(U)
        i,j=min(A&X),min(A&Y)
        assert edge(A-{i}) != edge(A-{j})
        total+=1
    assert total==comb(22,9)==497420
    size=sum(comb(12,r)*comb(10,12-r) for r in range(3,12,2))
    assert size==323344
    print("Edges:",size,"| 9-sets missing an edge:",total,"| tau = 10")

def optimum(H):
    assert len(H)==22 and all(map(edge,H))
    degrees=[sum(z in e for e in H) for z in range(22)]
    assert degrees==[12]*22
    # Primal weights 1/12 on all vertices cover every 12-set.
    # Dual weights 1/12 on every atom, zero elsewhere, saturate every vertex.
    assert all(F(d,12)==1 for d in degrees)
    primal=F(len(X|Y),12)
    dual=F(len(H),12)
    assert primal==dual==F(11,6)<F(3600*12,3601*3)
    # Ordered samples, diagonal INCLUDED. Cauchy bound is 12^2/22.
    assert len(H[0]&H[1])==4
    raw=F(sum(len(e&f) for e in H for f in H),22**2)
    assert raw==F(12**2,22)==F(72,11)>3*F(3601,3600)
    print("C8: tau* =",dual,"| min E =",raw,"| min I =",raw/3)

def packing(H):
    sep=min(len(e-f) for i,e in enumerate(H) for j,f in enumerate(H) if i!=j)
    assert sep==3 and len(set(map(frozenset,H)))==22
    c=F(3601,19200)
    assert (1-c)**(-12)<13<len(H)  # all 0 <= d < 3
    assert 12*c<3                 # d >= 3, AM-GM in the note
    # For d=3/2 and w=3/5 compare squares, so no radicals are rounded.
    w=F(3,5)
    squared=w**3/(1-c+c*w)**24
    assert F(21,20)**6<squared<len(H)**2
    assert F(1184795,1000000)**2 < squared < F(1184805,1000000)**2
    print("C9: min directed difference =",sep,"| 22 atoms if d < 3, 1 otherwise")

def main():
    H=list(atoms())
    tau()
    optimum(H)
    packing(H)
    # An atom repeated in place of another still passes the edge predicate.
    bad=H[:-1]+[H[0]]
    assert all(map(edge,bad))
    for check in [optimum,packing]:
        try:
            check(bad)
        except AssertionError:
            continue
        raise AssertionError("Defective law accepted")
    print("Rejected: repeated atom (degree and separation tests).")

if __name__=="__main__":
    main()
