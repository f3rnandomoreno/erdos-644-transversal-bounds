"""Finite checks for the integer profile bounds. Run in Python 3.10+ without -O."""
from itertools import combinations, product
from collections import Counter

def target(k):
    return (3*k + 5)//4

def fano_groups(p, o):
    # A class contributes one removable omission iff its occupancy is odd.
    initial=(p+o)//2
    drops=(1,1,1) if o==3 else (o,0,0)
    groups=tuple(initial-x for x in drops)
    assert min(groups)>=0 and sum(groups)==(3*p+o)//2
    return groups

def fano_load(p, o):
    groups=fano_groups(p,o)
    odd=sum(x%2 for x in groups)
    return sum(x//2 for x in groups)+min(2,odd)

def rounding():
    checked=0
    for p in range(501):
        for o in range(p%2,min(4,p)+1,2):
            for k in range(max(p,1),p+6):
                exceptional=p==k and o==4 and k%4==2
                assert (fano_load(p,o)>target(k)) == exceptional
                checked+=1
    print("group sizes, p<=500 and 0<=k-p<=5",checked)

def two_tau(n,m,k,profiles):
    # Count the largest possible independent set for each possible free size on the left.
    best=0
    for left in range(n+1):
        chosen=max((a for a in profiles if a<=left),default=None)
        right=m if chosen is None else min(m,k-chosen-1)
        if right>=0:
            best=max(best,left+right)
    return n+m-best

def check_rows(rows,n,m,k,profiles):
    assert len(rows)==7
    ground=set(range(n+m))
    for row in rows:
        assert row<=ground and len(row)==k
        assert len(row.intersection(range(n))) in profiles
    missing={frozenset(j for j,row in enumerate(rows) if x not in row) for x in ground}
    assert all(not a.isdisjoint(b) for a,b in product(missing,repeat=2))

def two_fano(n,m,k,profiles,x):
    rows=[set() for _ in range(7)]
    group=[[] for _ in range(3)]
    for offset,a in ((0,x),(n,k-x)):
        u=(3*a+1)//2
        # Construct missing groups directly. For odd a the doubled vertex
        # is omitted from rows 0,1 and assigned to row 1.
        q=(a+1)//2
        counts=(q-a%2,q,q)
        start=offset
        whole=set(range(offset,offset+u))
        for j,c in enumerate(counts):
            part=list(range(start,start+c))
            group[j].extend(part)
            rows[j].update(whole-set(part))
            start+=c
        if a%2:
            rows[0].remove(offset+counts[0])
    assert tuple(map(len,group))==fano_groups(k,x%2+(k-x)%2)
    forbidden=[set() for _ in range(7)]
    for g,vertices in enumerate(group):
        pair={3,4,5}-{3+g}
        opposite={3,4,5,6}-pair
        for idx,v in enumerate(vertices):
            for j in (pair if idx%2==0 else opposite):
                forbidden[j].add(v)
    assert max(map(len,forbidden))<=target(k)
    for j in range(3,7):
        left=sorted(set(range(n))-forbidden[j])
        right=sorted(set(range(n,n+m))-forbidden[j])
        a=next(a for a in profiles if a<=len(left) and k-a<=len(right))
        rows[j].update(left[:a])
        rows[j].update(right[:k-a])
    return rows

def reserve(n,m,k,x,y):
    # x,y are the left occupancies of A,B.
    rows=[set() for _ in range(7)]
    for offset,size,a,b in ((0,n,x,y),(n,m,k-x,k-y)):
        assert 4*b<=3*size and 9*a+8*b+4<=9*size
        v=(4*b+2)//3
        assert 2*v<=3*(size-a)
        need=max(a-(size-v),0)
        for j in range(3):
            rows[j].update(range(offset+v,offset+v+a-need))
            rows[j].update(range(offset+j*need,offset+(j+1)*need))
        for j in range(4):
            rows[3+j].update(offset+q%v for q in range(j*b,j*b+b))
    return rows

def gap(n,m,k,h1,h2):
    if 4*h2<=3*m:
        return reserve(n,m,k,h1,k-h2)
    return reserve(n,m,k,k-h2,h1)

def all_two():
    counts=Counter()
    for k in range(1,10):
        for n in range(2*k+1):
            for m in range(n,2*k+1):
                available=range(max(0,k-m),min(n,k)+1)
                for size in range(1,len(available)+1):
                    for P in combinations(available,size):
                        counts['all']+=1
                        tau=two_tau(n,m,k,P)
                        if tau<=target(k):
                            continue
                        counts['above']+=1
                        x=next((x for x in P if 3*x<=2*n and 3*(k-x)<=2*m),None)
                        if x is None:
                            h1=min(x for x in P if 3*x>2*n)
                            h2=min(k-x for x in P if 3*(k-x)>2*m)
                            rows=gap(n,m,k,h1,h2)
                            counts['reserve']+=1
                        else:
                            rows=two_fano(n,m,k,P,x)
                            counts['fano']+=1
                        check_rows(rows,n,m,k,P)
    print("two classes, k<=9, 0<=n<=m<=2k",dict(counts))

def gap_parameters():
    count=0
    for k in range(1,51):
        L=target(k)-1
        for n in range(1,(3*k+1)//2):
            for m in range(n,(3*k+1)//2):
                if n+m<3*L+2:
                    continue
                for h1 in range(2*n//3+1,min(n,k)+1):
                    for h2 in range(2*m//3+1,min(m,k)+1):
                        if h1+h2>n+m-L:
                            continue
                        rows=gap(n,m,k,h1,h2)
                        check_rows(rows,n,m,k,(h1,k-h2))
                        count+=1
    print("reserve parameters, k<=50",count)

def three_high():
    counts=Counter()
    for k in range(1,16):
        entries=[(z,x,y) for z in range((k+2)//3)
                 for x in range(z+1) for y in range(z-x+1)]
        for inputs in product(entries,repeat=3):
            P=[]
            for j,(z,x,y) in enumerate(inputs):
                row=[x,y,z-x-y]
                row.insert(j,k-z)
                P.append(row)
            d=[sum(column)-k for column in zip(*P)]
            d=d[:3]
            if 3*max(d)<=k:
                copies=[2,2,2]
                copies[d.index(min(d))]=3
                counts['322']+=1
            else:
                copies=[3,3,3]
                copies[d.index(max(d))]=1
                counts['331']+=1
            loads=[sum(a*b for a,b in zip(column,copies)) for column in zip(*P)]
            assert sum(loads)==7*k and max(loads)<=3*k
    print("three high classes, k<=15",dict(counts))


def optional():
    cases=0
    for c in range(101):
        for b in range(c+1):
            condition = 2*((4*b+2)//3)<=3*(c-b)
            if 2*b<=c and c!=2:
                assert condition
            if condition:
                assert 3*b<=2*c
                for a,y in product(range(b+1),repeat=2):
                    v=(4*y+2)//3
                    assert v<=c and 2*v<=3*(c-a)
                    cases+=1
    print("optional block, c<=100",cases)

def attainment():
    for k in range(9,1001):
        m,j=divmod(k,4)
        n=k+target(k)-1 if j else 7*m+1
        assert 6*n<=11*k
        if j:
            assert n>7*((2*n-3*k)//2)
        else:
            assert n+2*(m+1)==3*(n-k) and target(k)==3*m+1
    print("attainment arithmetic, 9<=k<=1000",992)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    rounding()
    three_high()
    all_two()
    gap_parameters()
    optional()
    attainment()
