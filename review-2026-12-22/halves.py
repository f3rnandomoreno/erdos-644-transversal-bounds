"""Erdos 644 / pevrcm. Finite lists of representatives, Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run without -O")

def bounds(n, b, r, a, H, D, M, t):
    """Unscaled units, strict root inequality may be weakened to >= H."""
    assert 0<=b<n and a>0 and H>=D>=0 and t>=0
    return (t*F(n-b,n)-2*D, M+(r-M)*F(1,n)-(H-D)**2*F(1,a))

def actual():
    n,b,r,a,H,D,M,t = 4096,2,4,2,F(7,6),F(1,256),F(11,6),F(7,6)
    lo,hi = bounds(n,b,r,a,H,D,M,t)
    assert lo-hi == F(505,1179648)>0
    print("Published bounds: lower",lo,"upper",hi,"gap",lo-hi)
    # Independent integer reconstruction in units of 1/768.
    # H=t=896, M=1408, D=3, r=3072, a=1536.
    # Check every admissible number j of exceptions in one row.
    row_min = min((n-j)*(896-6) for j in range(b+1))
    # Sum of squared frequencies on one half is at least mass^2/a.
    half_mass = n*893
    sq_cap = n*3072+n*(n-1)*1408
    # Multiply both sides by the number of coordinates in the half.
    assert 1536*n*row_min > 1536*sq_cap-half_mass**2
    assert F(1536*sq_cap-half_mass**2,1536*768*n*n)==hi
    assert F(row_min,768*n)>=lo

def toy():
    # A={0,1}. Each list has a point in the unqueried half and
    # a free pair in {2,...,7}. Enumerate ALL sets of 3 distinct
    # representatives, applying the within-side test directly.
    lists = []
    for core in (0,1):
        pool = [frozenset((core,*p)) for p in combinations(range(2,8),2)]
        choices = [C for C in combinations(pool,3)
                   if all(len(x&y)<=1 for x,y in combinations(C,2))]
        assert len(choices)==15
        lists.append(choices)
    counts = [0,0,0]
    for X,Y in product(*lists):
        cross = [[len(x&y) for y in Y] for x in X]
        mean = F(sum(map(sum,cross)),9)
        assert mean==F(2,3)
        for i,(b,t) in enumerate([(1,2),(2,2),(1,1)]):
            lo,hi = bounds(3,b,3,1,1,0,1,t)
            assert mean<=hi
            if all(sum(z<t for z in row)<=b for row in cross):
                assert lo<=mean
                counts[i]+=1
    assert counts==[0,15,120],counts
    print("Toy: 225 ordered pairs of lists | survivors (b,t)=(1,2),(2,2),(1,1):",*counts)

def deletion():
    # All pairs of 4-sets on eight points, both queried halves of size two.
    # Test the 2D loss separately, including equality.
    S = [set(p) for p in combinations(range(8),4)]
    P,Q = {0,1},{2,3}
    losses=[]
    for x,y in product(S,repeat=2):
        if len(x&P)>1 or len(y&Q)>1:
            continue
        z,w=x-P,y-Q
        loss=len(x&y)-len(z&w)
        assert 0<=loss<=2 and not (z&w&(P|Q))
        losses.append(loss)
    assert len(losses)==3025 and [losses.count(i) for i in range(3)]==[1025,1600,400]
    print("Deletion:",len(losses),"pairs | replacing 2D by D fails on",losses.count(2))

if __name__=="__main__":
    actual()
    toy()
    deletion()
