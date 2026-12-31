"""Independent finite tests for the four-row bounds and the finite reduction.

Run with Python 3.10 or later. These checks complement the proof. A numeric
tuple or a set of allowed point types need not arise from an actual P7 family.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from itertools import product, combinations_with_replacement


def require(result, *why):
    if not result:
        raise ArithmeticError(why)


def routes():
    # Coordinates are A,C,B,D,E,F. The first and second replies omit
    # X union M and K union M union AE respectively.
    A,C,B,D,E,F = bits = [1 << i for i in range(6)]
    def membership(mask):
        a,c,b,d,e,f = [bool(mask & t) for t in bits]
        x, y = a and c, b and d
        M = (a or c) and (b or d)
        K = y and e
        if e and (x or M) or f and (M or K or (a and e)):
            return
        L, Lp = a and (b or d), c and (b or d)
        ef = e and f
        one = (M and (x or y)) or K or (x and f) or ef
        omit_c = (L or K or (a and f), L or (y and f) or (a and e), ef)
        old = (Lp or K or (c and f), Lp or (y and not K) or (c and e), ef and not c)
        copy = (Lp or K or (c and f and not e), Lp or y or (c and e), ef and not c)
        return one, omit_c, old, copy
    def allowed(v):
        left,right,split = v
        return {(left or (split and x), right or (split and not x)) for x in (False,True)}
    seen = [0]*4
    masks = {x:membership(x) for x in range(64) if membership(x)}
    for (x,xs),(y,ys) in product(masks.items(), repeat=2):
        for i,needed in enumerate((63,63^C,63^A,63^A)):
            if (x|y)&needed != needed:
                continue
            if i == 0:
                require(xs[i] and ys[i], x,y,i)
                seen[i] += 1
                continue
            for (p,q),(p1,q1) in product(allowed(xs[i]), allowed(ys[i])):
                require(p and p1 or q and q1, x,y,i)
                seen[i] += 1
    require(all(seen))
    print("Six-row point types",len(masks),"ordered tests by route",seen)


def representatives():
    # Exhaust all nonempty families of nonempty subsets of four points.
    # Row x is encoded by the bit in position x of the family mask.
    rows = range(1,16)
    avoid = [sum(1 << x for x in rows if not x&z) for z in range(16)]
    @lru_cache(maxsize=None)
    def build(H,s):
        if not H:
            return 0
        mask = H & -H
        x = mask.bit_length()-1
        if s:
            for a in (1,2,4,8):
                if a & x:
                    mask |= build(H & avoid[a],s-1)
        return mask
    counts = [0,0,0]
    compressed = 0
    witnesses = 0
    for H in range(2,1<<16,2):
        k = max(x.bit_count() for x in rows if H & (1<<x))
        counts[0] += 1
        for s in range(5):
            V = build(H,s)
            require(V & ~H == 0 and V.bit_count() <= (k+1)**s)
            tests = [avoid[z] for z in range(16) if z.bit_count() <= s]
            for a in rows:
                bit = 1 << a
                if V & bit and all(V & t != bit for t in tests):
                    V ^= bit
            require(V.bit_count() <= comb(k+s,s))
            for a in rows:
                bit = 1 << a
                if V & bit:
                    require(any(V & t == bit for t in tests))
                    witnesses += 1
            compressed += 1
            for z in range(16):
                if z.bit_count()>s:
                    continue
                require(bool(V&avoid[z]) == bool(H&avoid[z]),H,s,z,V)
                counts[1] += 1
            if s in (1,2,3):
                for S in range(16):
                    if S.bit_count() != s:
                        continue
                    for a in rows:
                        if H >> a & 1:
                            require(V & avoid[S & ~a],H,s,S,a,V)
                            counts[2] += 1
    print("Families, veto decisions, support transfers", *counts)
    print("Minimal representatives, private witnesses", compressed, witnesses)


def stability():
    # Use the exact maximum score of the list in place of its universal
    # lower bound. No resistance hypothesis is needed for this identity.
    U = range(1,8)
    def dot(u,v):
        return sum(x*y for x,y in zip(u,v))
    def vector(v):
        return [sum(int(bool(x&b)) for x in v) for b in (1,2,4)]
    def multiset(mask,n):
        return combinations_with_replacement([x for x in U if mask >> x & 1],n)
    total = checks = 0
    for H in range(2,1<<8,2):
        A = [x for x in U if H >> x & 1]
        k = max(x.bit_count() for x in A)
        for N in range(1,7):
            def cost(L):
                return sum((x&y).bit_count() for i,x in enumerate(L) for y in L[:i])
            L = min(multiset(H,N),key=cost)
            d = vector(L)
            maximum = max(dot(vector([x]),d) for x in L)
            for x in A:
                inner = dot(vector([x]),d)
                require(inner+k >= maximum)
                require(N*(inner+k) >= dot(d,d))
                total += 1
            for b in range(1,6):
                for G in multiset(H,b):
                    p = vector(G)
                    d2 = sum((N*x-b*y)**2 for x,y in zip(p,d))
                    require(d2 + b*b*N*maximum <= N*N*dot(p,p)+2*k*N*b*b)
                    checks += 1
    print("Exchange tests", total, "squared-distance tests", checks)


def prune():
    # w(x)=i/5. All nonnegative integer numerators between 0 and 5.
    count = rows = 0
    for w in product(range(6),repeat=5):
        h = sum(w)
        t = min(w)
        for k in range(1,6):
            if k*h >= 25:
                continue
            require(k*t < 5 and 5*(h-5*t) <= h*(5-k*t))
            count += 1
            for mask in range(1,32):
                if mask.bit_count()>k:
                    continue
                z = sum(x for j,x in enumerate(w) if mask >> j & 1)
                if z >= 5:
                    require(z-t*mask.bit_count() >= 5-k*t)
                    rows += 1
    print("Removals",count,"preserved row constraints",rows)


def endpoints():
    U=Q(19,90)
    require(Q(41,200)<Q(32,155))
    require(Q(1,132)+Q(451,18000)>Q(1,31))
    require(2*U**2+(Q(1,3)-2*U+U**2)*Q(6,5)>Q(451,18000))
    require(Q(529,250)<3)
    require(Q(3600,124)==Q(900,31))
    require(Q(3*125,124)-Q(57,20)==Q(27,155)<Q(9,40))
    require(Q(7,192)>Q(1,31))
    require(min(Q(17,120),Q(1,54),Q(71,3600))>Q(1,62))
    require((1-U)*Q(4,3)-(1+U)*Q(9,20)>Q(1,31))
    require((1-5*U*U)/20>Q(1,31))
    for d in [0,Q(89,640)]:
        require(Q(1,31)+Q(5,31)*d>Q(1,38)+d/5)
    require(Q(1,120)+Q(89,640)/3>Q(1,38)+Q(89,640)/5)
    m,x,y,S,d=19,35,42,3,Q(1,300)
    C=8*x+4*y+3*S
    require(C==457 and 3*x>=5*m and x<=y)
    require(20*C>481*m and 72*x+52*y+31*S>250*m)
    require(d<Q(1,250) and 20*C<=481*(m+d) and 22*C>529*(m+d))
    def ceildiv(x,y): return -((-x)//y)
    for m in range(1,100001):
        k=4*m
        require(ceildiv(372*(250*m+1)-248*k,248)==371*m+2)
        n=186*k
        require(n*(250*m+1)-248*k-250*m*(n-1)==2*m)
        require(22*ceildiv(481*m+1,20)>=529*m+3)
        require(Q(248*k,250*m+1)<Q(124*k,125*m)<Q(152*k,153*m)<Q(3600*k,3601*m))
    require(ceildiv(371*(250*186+1)-248*744,248)==370*186)
    print('100000 worst-rank margins checked. Scalar examples at m = 19 and m = 186.')



def tilted_squares():
    # Endpoint values for the bilinear interpolation in the opposite case.
    U,D0 = Q(19,90), Q(41,200)
    for r,D in product((-2*U,-U),(D0,Q(6,5))):
        n = -U*r-U*U
        require(2*n+(Q(1,3)+r+n)*D >= Q(451,18000))
    counter = 0
    for i,j in product(range(-19,20),repeat=2):
        u,v = Q(i,90),Q(j,90)
        r,n = u+v,u*v
        for s in (Q(0),Q(19,20)):
            for t in (Q(0),Q(19,20)):
                X,Y = (Q(9,2)-s)*u,(Q(9,2)-t)*v
                B = (u-v)*(X-Y)
                require(B >= -n/12 and B >= (u-v)**2-n/8)
                if n <= 0:
                    require(B >= Q(7,2)*(u-v)**2)
                for D in (Q(0),D0/2,D0):
                    gap = 5*D/31 + D*r + Q(8,25)*r*r
                    require(gap == (25*D+16*r)**2/800 + D*(Q(5,31)-25*D/32))
                    require(gap >= 0)
                    counter += 1
    print("Rational comparisons of local potentials",counter)


def two_cuts():
    # The two scalar multipliers and the rational slope, using exact fractions.
    trials = 0
    for j in range(1001):
        v = Q(4000+j,5000)
        P,N = 668-540*v,1682-1365*v
        require(P>0 and N>=317)
        require(Q(5,2)-N/P == 3*(5*v-4)/P)
        require(725*P-292*N == 236*(30*v-29))
        rho = 7*(5*v-4)/10
        require(0<=rho<=1 and rho+3/v>=Q(11,3))
        require(20*(43-39*v)+48*(5*v-4)==P)
        require(50*(43-39*v)+117*(5*v-4)==N)
        trials += 1
    require(Q(2853,1450)-Q(59,30) == Q(2,2175))
    require((6+Q(2853,1450))/4==Q(11553,5800))
    cases = 0
    for k in range(1,151):
        for T in range(k+1):
            L=4*T-3*k
            if L<2 or 13*T>11*k+2:
                continue
            for w in range(k-T+1):
                if 2*L>5*w+2 or L<2*w+2:
                    continue
                B = (k+L-2*w-1)//2
                require(0<=B<=T and 4*T<=4*(k-T)+9*(T-B))
                require(2*B+L-2*w-k>=2*(L-1)-4*w)
                cases += 1
    print("Rational slopes and two-veto scalar cases", trials, cases)


def residuals():
    # A concrete family consists of every k-subset attaining the weight
    # threshold. None of the counts below presupposes P7.
    pts = range(5)
    tested = [0]*8
    for w in combinations_with_replacement(range(6),5):
        if not (5<=sum(w)<=10):
            continue
        def weight(S): return sum(w[x] for x in pts if S>>x & 1)
        M=sum(w)
        vals=[weight(S) for S in range(32)]
        for k in (2,3):
            H=[a for a in range(32) if a.bit_count()==k and vals[a]>=4]
            if not H:
                continue
            T=min(Z.bit_count() for Z in range(32) if all(Z&a for a in H))-1
            if T>k:
                continue
            tested[0]+=1
            for U in range(32):
                u=U.bit_count()
                if u<=T:
                    require(4*(T-u)<=k*(M-4-vals[U]))
                    tested[1]+=1
            zeros=set()
            for R in combinations_with_replacement(H,6):
                d=[sum((a>>i)&1 for a in R) for i in pts]
                if max(d)>4:
                    continue
                Q4=sum(1<<i for i in pts if d[i]==4)
                require(24+M-vals[Q4]<=4*M)
                tested[2]+=1
                if Q4==0:
                    P=sum(1<<i for i in pts if d[i]==3)
                    require(M-vals[P]<=3*(M-8))
                    zeros.add(P)
            for P,U in product(zeros,repeat=2):
                S=P&U
                require(M-vals[S]<=6*(M-8))
                for F in H:
                    require(4*T<=4*(F&S).bit_count()+7*k*(M-8))
                    tested[3]+=1
            for h in range(T+1):
                X=(1<<5)-(1<<(5-h))
                K=[a for a in H if a&X==0]
                require(bool(K))
                mu=w[4-h]
                require(4<=k*mu and 4*h<=k*vals[X])
                for B in combinations_with_replacement(K,5):
                    d=[sum((a>>i)&1 for a in B) for i in pts]
                    if max(d)<=3:
                        P=sum(1<<i for i in pts if d[i]==3)
                        require(vals[P]>=20-2*M)
                        if M>=8:
                            require(4*T<=4*P.bit_count()+3*k*(M-8))
                        else:
                            require(P.bit_count()>T and T*(20-2*M)<=P.bit_count()*(M-4))
                        tested[4]+=1
                    ext=[sum(1<<i for i in pts if d[i]>=3),sum(max(0,t-3) for t in d)]
                    eligible=[]
                    for a in K:
                        e=ext[1]+(ext[0]&a).bit_count()
                        require(24+3*vals[X]<=3*M+mu*e)
                        require(12*h<=4*e+3*k*max(M-8,0))
                        tested[5]+=1
                        if e<=3*h:
                            eligible.append(a)
                    for a,b in combinations_with_replacement(eligible,2):
                        if ext[1]+(ext[0]&(a|b)).bit_count()>3*h: continue
                        require(max(vals[a&~b],vals[b&~a])<=3*(M-8))
                        tested[6]+=1
                        tested[7]+=a!=b
    require(all(tested))
    print("Weights, extensions, six-lists, traces, five-lists, residuals, links, distinct links",*tested)


if __name__ == "__main__":
    routes()
    endpoints()
    tilted_squares()
    representatives()
    stability()
    prune()
    two_cuts()
    residuals()
    print("Independent finite checks passed.")
