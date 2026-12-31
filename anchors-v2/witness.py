"""Construct the weighted witnesses. Python integers are point bitsets."""
from itertools import combinations
from functools import reduce
from operator import or_
import json

def merge(parts):
    return reduce(or_,parts,0)

def bottom(mask,n):
    if n==0:
        return 0
    if mask.bit_count()<n:
        raise ValueError("insufficient points")
    lo,hi=0,mask.bit_length()
    while lo+1<hi:
        j=(lo+hi)//2
        if (mask & ((1<<j)-1)).bit_count() >= n:
            hi=j
        else:
            lo=j
    return mask & ((1<<hi)-1)

def sequence(mask):
    while mask:
        q=mask & -mask
        yield q
        mask ^= q

def balanced(k):
    m,r=divmod(k,10)
    return [m]*(10-r)+[m+1]*r

def make(lengths):
    k=sum(lengths)
    if len(lengths)!=10 or lengths!=sorted(lengths) or min(lengths)<=0 or k<97 or 8*sum(lengths[:4])<=3*k:
        raise ValueError("lengths")
    tags=sorted(sum(1<<j for j in c) for c in combinations(range(6),3) if 0 in c)
    blocks={}
    ptr=0
    for t,b in zip(tags,lengths):
        for j in (t,t^63):
            blocks[j]=((1<<b)-1)<<ptr
            ptr+=b
    whole=(1<<(2*k))-1
    marks=merge(m & -m for m in blocks.values())
    ordinary=whole ^ marks
    triples={}
    for i3 in sorted(blocks):
        K=blocks[i3]
        b=K.bit_count()
        P={}
        U={}
        for i in sequence(i3):
            P[i]=merge(z for t,z in blocks.items() if t&i3==i3^i)
            U[i]=merge(z for t,z in blocks.items() if t&i3==i)
        active=[z for t,z in blocks.items() if (t&i3).bit_count()==2]
        stock=merge(active) & ordinary
        reserve=merge(1<<(z.bit_length()-1) for z in active)
        seeds=merge(bottom(z&ordinary,1) for z in active[:4])
        X=seeds | bottom(stock & ~reserve & ~seeds,b-4)
        F=merge(U.values()) | X
        extra=[F]
        for i in sequence(i3):
            free=ordinary & ~(K|P[i]|U[i]|X)
            first=merge(bottom(z & free,1) for z in blocks.values() if z & free)
            extra.append(first | bottom(free & ~first,k-first.bit_count()))
        triples[str(i3)]=[hex(z) for z in extra]

    # Assign the two triples of nonconcurrent lines in each of ten packets.
    seeds=[bottom(z&ordinary,3) for z in blocks.values()]
    protected=merge(seeds)
    N=(k+3)//4
    slots=7*N-60
    extra=bottom(ordinary & ~protected,min(slots,(ordinary & ~protected).bit_count()))
    extra|=bottom(marks,slots-extra.bit_count())
    pool=sequence(extra)
    seven=[0]*7
    for t in range(N):
        packet=(list(sequence(seeds[2*t]))+list(sequence(seeds[2*t+1]))+[next(pool)]
                if t<10 else [next(pool) for j in range(7)])
        for i,point in enumerate(packet):
            for j in range(7):
                if (j-i)%7 not in (0,1,3):
                    seven[j]|=point
    for j,F in enumerate(seven):
        keep=F&protected
        seven[j]=keep | bottom(F&~keep,k-keep.bit_count())

    # Vetoes with h-1 points. The second sample leaves many forced marks.
    h=2*sum(lengths[:4])
    tries=[(1<<(h-1))-1,bottom(ordinary,h-1),bottom(whole & ~((1<<k)-1),h-1),
           bottom(whole//3,h-1)]
    replies=[]
    for veto in tries:
        reps=[]
        for z in blocks.values():
            a=z&~veto
            if a:
                reps.append(bottom((a&ordinary) or a,1))
        first=merge(reps[:13])
        reply=first|bottom(ordinary&~veto&~first,k-first.bit_count())
        replies.append([hex(veto),hex(reply)])
    return {"lengths":lengths,"triples":triples,"free":[hex(z) for z in seven],"replies":replies}

if __name__=="__main__":
    print(json.dumps(make(balanced(97)),indent=2,sort_keys=True))
