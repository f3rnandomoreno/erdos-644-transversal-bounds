"""Independent mask counts for the review example and its competitor."""
from itertools import combinations, combinations_with_replacement
from collections import Counter

def require(test, name):
    if not test:
        raise ValueError(name)

def verify(rows, n, k):
    require(len(rows) == 6 and all(len(a)==k for a in rows), "size")
    count = Counter(sum(1<<j for j,a in enumerate(rows) if x in a) for x in range(n))
    require(all(t.bit_count() <= 4 for t in count), "maximum degree")
    high = {t for t in count if t.bit_count()==4}
    q = sum(count[t] for t in high)
    active = {i for i in range(6) if any(t >> i & 1 for t in high)}
    pairs = sum(count[u]*count[v] for u,v in combinations(count,2) if u|v==63)
    if n <= 120:
        ground = set(range(n))
        require(all(a <= ground for a in rows), "domain")
        direct = sum(all(u in a or v in a for a in rows)
                     for u,v in combinations_with_replacement(ground,2))
        require(pairs == direct, "pair enumeration")
    return q,len(active),pairs

def boxes(sizes):
    ptr = 0
    for s in sizes:
        yield set(range(ptr,ptr+s))
        ptr += s

def run(m):
    n,k=7*m+2,4*m+1
    Q,N,R1,R2,R3,R4 = boxes([3*m,1,m,m,m,m+1])
    U=R1|R2|R3|R4
    first = [Q|N|b for b in (R1,R2,R3)]+[Q|R4,U,U]
    A,B,C,Y,Z = boxes([m,m,m,2*m+1,2*m+1])
    trial = [a|b for a in (A|B,B|C,C|A) for b in (Y,Z)]
    q1,a1,e1 = verify(first,n,k)
    q2,a2,e2 = verify(trial,n,k)
    require(q1==q2==3*m and (a1,a2)==(4,6), "two first minimizers")
    require(e1==3*m*k+m+1, "example count")
    require(e2==3*m*m+(2*m+1)**2 < 12*m*m <= e1, "competitor count")
    if m <= 5:
        print(f"m={m}  q={q1}  example={e1}  four-position lower={12*m*m}  competitor={e2}")
    return trial

for m in [*range(2,202),500,1000,2048]:
    run(m)
print("203 ranks passed")
test = run(6)
try:
    verify([test[0]]*6,44,25)
except ValueError as ex:
    require(str(ex)=="maximum degree", "unexpected rejection")
    print("Rejected six identical rows")
else:
    raise ValueError("missed invalid list")

# Every possible endpoint outside the omitted row. Bits 0 to 2 are the
# remaining active positions. Bits 3 and 4 are the inactive positions.
masks=[t for t in range(32) if t.bit_count()<=3]
valid=0
for a,b in combinations_with_replacement(masks,2):
    if a|b != 31:
        continue
    valid+=1
    x,y=sorted((a,b),key=lambda t:(t&7).bit_count(),reverse=True)
    s=(x&7).bit_count()
    require(s>=2, "orientation")
    if s==3:
        require(x==7 and (y&24)==24, "centre partners")
    else:
        require(((y&7)&(7^(x&7)))==(7^(x&7)) and y!=7, "double partners")
print(f"{valid} new pair types checked, including degree-two partners")
