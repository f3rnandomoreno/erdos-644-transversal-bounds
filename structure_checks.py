"""Independent finite checks for the intersection interval manuscript.
All incidence multiplicities below are unnormalized point counts.
Run with Python >= 3.10, assertions enabled.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from random import Random
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O so the assertions are enabled.")
counts = Counter()

def initial_query(m, h, x, y, z):
    # A,B,C bit 1,2,4. Start from incidence types.
    base = {7:h,6:x-h,3:y-h,5:z-h}
    assert min(base.values()) >= 0
    priv = []
    topups = []
    for bit in (1,2,4):
        used = sum(n for sig,n in base.items() if sig & bit)
        top = max(0, m-used)
        topups.append(top)
        priv.append(4*m-used-top)
    assert min(priv) >= 0
    cost = sum(base.values()) + sum(topups)
    assert cost <= 3*m+1
    if sum(topups):
        assert cost <= 3*m
    elif cost > 3*m:
        counts["initial T, no deficit"] += 1
    return priv

def test4(m,h,x,y,z,a,b,c, *, fault=None):
    # y<=z by symmetry. A,B,C,D bit 1,2,4,8.
    # Blocks are a list of (membership in ABCD, query membership, count).
    T = 3*m+1
    blocks = [(7,7,h)]
    if x+a <= T:
        counts['direct'] += 1
        blocks.extend([(6,1,x-h),(9,1,a),(3,2,y-h),(12,2,c),(5,4,z-h),(10,4,b)])
    else:
        v=y+z-h
        if 2*x+v+y-h>3*T-4*m:
            counts['outside required range'] += 1
            return
        e=max(0,v+b+c-T)
        counts['move+copy' if e and y>h else 'move' if e else 'split'] += 1
        blocks.extend([(3,3 if e else 1,y-h),(5,1,z-h),(10,1,b),
                       (12,1,c-e),(12,2,e),(6,6,x-h)])
        q2load=sum(n for sig,q,n in blocks if q&2)
        first=min(a,T-q2load)
        blocks.extend([(9,2,first),(9,4,a-first)])
    rest=4*m-a-b-c
    assert rest>=0
    for bit in (1,2,4):
        slack=T-sum(n for sig,q,n in blocks if q&bit)
        assert slack>=0
        take=min(rest,slack)
        blocks.append((8,bit,take))
        rest-=take
    assert rest==0
    for bit in (1,2,4):
        # Private points in A, B and C, including the initial topups.
        blocks.append((bit,0,4*m-sum(n for sig,q,n in blocks if sig&bit)))
    assert min(n for sig,q,n in blocks)>=0
    if fault == 'lost copy':
        blocks = [(sig,1 if sig==3 else q,n) for sig,q,n in blocks]
    if fault == 'unplaced private':
        blocks = [(sig,0 if sig==8 else q,n) for sig,q,n in blocks]
    live=[(sig,q) for sig,q,n in blocks if n]
    assert sum(n for sig,q,n in blocks if sig&8)==4*m
    assert all(sig!=15 for sig,q in live)
    for (r,t),(s,u) in combinations(live,2):
        if r|s==15 and not t&u:
            raise UncoveredPair(m,h,x,y,z,a,b,c,blocks,r,s)

class UncoveredPair(AssertionError):
    pass

def enumerate_incidence(m):
    upper=11*m//6
    vmax=(7*m+6)//6
    for h in range(vmax+1):
        for x in range(h,upper+1):
            for y in range(h,vmax+1):
                for z in range(y,vmax-y+h+1):
                    A,B,C=initial_query(m,h,x,y,z)
                    for a in range(min(A,upper)+1):
                        for b in range(min(B,upper)+1):
                            for c in range(min(C,upper,4*m-a-b)+1):
                                test4(m,h,x,y,z,a,b,c)

def change(r,e,mask):
    if not (r & e):
        return r
    missing=mask & ~r
    first=missing & -missing
    return (r^e)|first

def check_exchange(m):
    # Up to permutation of the root choose one reference and a fixed external e.
    mask=(1<<m)-1
    e=1<<m
    points=[1<<i for i in range(4*m)]
    for subset in combinations(points,m):
        r=sum(subset)
        t=change(r,e,mask)
        assert t.bit_count()==m and (r|t).bit_count()<=m+1 and not (t&e)
        for out in subset:
            for inc in points:
                if r&inc: continue
                s=(r^out)|inc
                if s<=r: continue
                u=change(s,e,mask)
                assert (u|t).bit_count()<=m+1 and (r|s|u|t).bit_count()<=m+2
                counts['exchanges']+=1

def sample_large():
    rng=Random(644)
    for m in range(1300000,1300006):
        M=11*m//6
        for _ in range(10000):
            v=rng.randint(0,(7*m+6)//6)
            h=rng.randint(0,v)
            y=rng.randint(h,(v+h)//2)
            z=v+h-y
            x=rng.randint(h,M)
            A,B,C=initial_query(m,h,x,y,z)
            a=rng.randint(0,min(A,M))
            b=rng.randint(0,min(B,M))
            c=rng.randint(0,min(C,M,4*m-a-b))
            test4(m,h,x,y,z,a,b,c)

def constants():
    n=4096
    d=F(1,256)
    L=F(7,6)
    M=3-L
    lower=L*(1-F(2,n))-2*d
    upper=M+(4-M)/n-(L-d)**2/2
    print('List gap',lower-upper)
    assert lower-upper == F(505,1179648)>0
    minimum=1300000
    assert minimum*(d-F(2,520))>1
    assert F(7,10)**3/6+F(7,10)**2/2+F(7,10)+1>2
    assert 520*12*F(7,10)<F(minimum,288)
    t=F(1,6)
    assert -t/12+t*t/4==-F(1,144)

def packing():
    # J is the intersection of an h-subset with a fixed set of size d.
    # Check the whole distribution against the mean-product and tail bounds.
    tested=0
    for size in range(1,37):
        for d in range((size+8)//9,size+1):
            for h in range(size+1):
                bins=[comb(d,j)*comb(size-d,h-j) for j in range(h+1)]
                total=comb(size,h)
                assert sum(bins)==total
                moment=F(sum(z<<(h-j) for j,z in enumerate(bins)),total<<h)
                tail=F(sum(bins[:h//18+1]),total)
                assert tail <= (1<<(h//18))*moment
                assert moment <= F(2*size-d,2*size)**h <= F(17,18)**h
                tested+=1
    assert (1-F(7,10))/18 == F(1,60)
    # The minimum of (5/3 - x)/(8 - 2x), 0<=x<=1, is at x=1.
    for x in (0,1):
        assert F(5,3)-x >= F(8-2*x,9)
    print("Hypergeometric distributions",tested)

def controls():
    for fault,args in [('lost copy',(6,0,11,2,3,9,8,7)),
                       ('unplaced private',(6,1,5,4,4,4,4,4))]:
        m,h,x,y,z,a,b,c=args
        caps=initial_query(m,h,x,y,z)
        assert all(w<=v for w,v in zip((a,b,c),caps))
        test4(*args)
        try:
            test4(*args,fault=fault)
        except UncoveredPair as exc:
            print("Detected",fault,"at types",exc.args[-2:])
        else:
            raise AssertionError(fault)
    # The energy comparison fails for n=1024. The estimate using 5m/3
    # alone does not give density 1/8. The specific scalar (1-0.7)/18
    # is below 1/59, without any claim about sharper logarithm estimates.
    assert F(7,6)*(1-F(2,1024))-F(2,256) < F(11,6)+F(13,6144)-(F(7,6)-F(1,256))**2/2
    assert F(5,3)-1 < F(8-2,8)
    assert (1-F(7,10))/18 < F(1,59)
    print("Detected three false scalar comparisons")

constants()
enumerate_incidence(6)
print("All m=6 sorted incidence parameters",counts)
counts.clear()
sample_large()
print("Large sample",counts)
counts.clear()
for m in range(1,6):
    check_exchange(m)
print("Exchange checks",counts)
packing()
controls()
