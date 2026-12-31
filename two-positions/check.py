"""Independent finite tests for the two-position obstruction, with integer arithmetic."""
from itertools import combinations
from random import Random

rnd = Random(644)

def choose(S,n):
    assert 0 <= n <= len(S)
    return frozenset(rnd.sample(sorted(S),n))

def lines(X,Y,m):
    """Six base rows witnessing failure with the reference on X."""
    X = sorted(X)
    Y = sorted(Y)
    v = [set(X[:3*m])] + [set(X[(3+2*i)*m:(5+2*i)*m]) for i in range(3)]
    p = [set(Y[3*i*m:3*(i+1)*m]) for i in range(3)]
    U = frozenset(X+Y)
    result = []
    for i,j in combinations(range(4),2):
        cut = v[i] | v[j] | p[(i^j)-1]
        assert len(cut) <= 8*m
        result.append(choose(U-cut,10*m))
    return result

def covers(rows):
    if not rows:
        return True
    # In a covering pair one coordinate may be taken in the first row.
    for x in rows[0]:
        left = [r for r in rows if x not in r]
        if not left or frozenset.intersection(*left):
            return True
    return False

def scenario(m,t):
    X = frozenset(range(9*m))
    Y = frozenset(range(9*m,18*m))
    U = X | Y
    L = X | frozenset(range(18*m,19*m))
    R = Y | frozenset(range(19*m,20*m))
    J = lines(X,Y,m)
    K = lines(Y,X,m)
    assert not covers([L]+J) and not covers([R]+K)
    assert all(len(set(M))==6 for M in [J,K])
    seed = frozenset(min(r & U) for r in [L,R]+J+K)
    W = seed | choose(U-seed,t+1-len(seed))
    assert len(W)==t+1 and all(r & W for r in [L,R]+J+K)
    return U,L,R,W,sorted(set(J+K), key=lambda r:sorted(r))

def small_checks():
    U,L,R,W,base = scenario(5,38)
    sample = [L,R]+base
    counts = [0,0,0,0]
    for j in range(1,7):
        for rows in combinations(sample,j):
            assert covers(rows)
            counts[0] += 1
    for rows in combinations(base,5):
        assert covers((L,R)+rows)
        counts[1] += 1
    for rows in combinations(sample,4):
        if frozenset.intersection(*rows):
            continue
        union = frozenset.union(*rows)
        signatures = {}
        for x in union:
            mask = sum(1<<j for j,r in enumerate(rows) if x in r)
            signatures.setdefault(mask,set()).add(x)
        adjacent = {i:frozenset().union(*(s for j,s in signatures.items() if i|j==15))
                    for i in signatures}
        for f in sample:
            inside = frozenset().union(*(s & f for i,s in signatures.items() if adjacent[i]))
            partners = frozenset().union(*(adjacent[i] for i,s in signatures.items() if s & f))
            if partners & f:
                continue
            assert len(inside)+len(partners)+min(len(inside),len(partners))>80
            counts[2] += 1
    for rows in combinations(sample,7):
        if not covers(rows):
            assert not (L in rows and R in rows)
            counts[3] += 1
    assert min(counts)>0
    print("Subsets of sizes 1 to 6, fixed pairs, independent replies, failures:", *counts)

def frames():
    tested,opposite,refs = 0,0,0
    for m in (5,8,11,15,32):
        k=10*m
        t0=(23*m-1)//3
        U,L,R,W,base=scenario(m,t0)
        sample=[L,R]+base
        for T in sorted({(3*k+5)//4,t0}):
            assert 4*T>=3*k+2 and 3*T<23*m
            def fill(V,P=frozenset()):
                assert P<=U-V and len(V)<=t0 and len(P)<k
                P=P|choose(W-V,1)
                return P|choose(U-V-P,k-len(P))
            for _ in range(75):
                A,D=rnd.choice(sample),rnd.choice(sample)
                if len(D-A)<T-5*m:
                    continue
                I=choose(A,5*m)
                J=choose(D-A,T-5*m)
                B=fill(I|J,U & (A-I))
                C=fill((A-I)|J,U-J-B)
                X=A|B|C
                assert B|C==U-J and not A&B&C and J<=D-X and len(X)>2*T
                P=(A&B)|(A&C)|(B&C)
                assert P<=U and len(P)>12*m and len(P-D)>6*m
                K=(A,B,C,D)
                # Reconstruct the actual covering graph on the union of the first three rows.
                parts={}
                for x in X:
                    mask=sum(1<<i for i,E in enumerate(K) if x in E)
                    parts.setdefault(mask,set()).add(x)
                nbr={i:frozenset().union(*(p for j,p in parts.items() if i|j==15))
                     for i in parts}
                live=frozenset().union(*(p for i,p in parts.items() if nbr[i]))
                Z=live&D
                Y=live-D
                assert P<=live and Z==D&X
                S=Z|choose(D-Z,(3*k+3)//4-len(Z))
                answers=[a for a in (L,R) if not a&S]+[fill(S) for _ in range(3)]
                refs+=sum(a in (L,R) for a in answers)
                b=(4*T-3*k)//2
                j=(4*T-3*k)//4
                assert len(S)==T-j and len(Y)>=3*b+1 and len(Z)+b<=T
                for F in answers:
                    assert 2*len((U-D)-F)<=3*m
                    assert 2*len(F&Y)>T+b and len(F&Y)>=2*b+1
                    for G in answers:
                        M=F&G&Y
                        assert len(M)>=b+1
                        N=frozenset().union(*(nbr[i] for i,p in parts.items() if p & M))
                        assert N<=Z and len(U & (M|N))>9*m
                        assert 9*len(F&G)>5*T
                        for H in answers:
                            assert F&G&H&Y and len((F&G&H)-D)>=b-j+1
                tested+=1
                opposite+=int(not A&D)
    assert tested>0 and opposite>0
    print("Sampled frames, opposite references, reference replies:",tested,opposite,refs)

def census():
    count=0
    for m in range(1,501):
        k=10*m
        for T in range((3*k+5)//4,8*m+1):
            count+=1
            r=(7*T-5*k)//9
            assert 9*(T-r)>5*T and 3*(T-r-(k-T))>2*T-k
            assert (18*m-(T-5*m)>2*T)==(3*T<23*m)
            if 3*T<23*m:
                assert T>=13 and T+(4*T-3*k)//2<9*m
    print("Integer parameter checks:",count)

def fixed_masks():
    # An explicit all-m example in units of m. The first three masks
    # are on X, the next four on Y. Columns index the six base rows.
    groups = [("023",3),("124",3),("135",3),("01",2),("25",2),("34",2),("045",3)]
    rows = [str(i) for i in range(6)]
    assert [sum(n for M,n in groups if i in M) for i in rows] == [8]*6
    assert [sum(n for M,n in groups[:3] if i not in M) for i in rows] == [6,3,3,3,6,6]
    assert all(set(M) & set(N) for M,_ in groups[:3] for N,_ in groups)
    # Check every complementary class of X triples after fixing 01 on Y.
    from itertools import combinations
    triples = [set(t) for t in combinations(rows,3) if len(set(t) & {"0","1"}) == 1]
    count=0
    for A,B in combinations(rows[2:],2):
        for P in triples:
            if not {A,B} <= P:
                continue
            for Q in triples:
                if {A,B} & Q or not P & Q:
                    continue
                assert ("0" in P) == ("0" in Q)
                count+=1
    assert count == 12
    checked=0
    for n in range(3,1201):
        m=3*n
        T=23*n-1
        sizes=[(9*m+i)//4 for i in range(4)]
        assert sum(sizes)==9*m
        cost=max(a+b+3*m for a,b in combinations(sizes,2))
        assert cost==(15*m+1)//2+int(m%4==2) and cost<=T
        assert 6*T+2<=46*m and 3*T<23*m
        assert 23*n-(T-5*m)>5*m
        for j in range((15*m+1)//2,T+1):
            # Sharp radius in any 2k-point ground set.
            r=(4*j-1)//9
            assert 9*(j-r)>5*j and 3*(j-r-(10*m-j))>2*j-10*m
            assert 6*(j-r-(10*m-j))>10*m
            checked+=1
    print("Fixed masks, complementary pairs and radius checks:",len(groups),count,checked)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("use Python with assertions enabled")
    small_checks()
    frames()
    census()
    fixed_masks()
    print("All finite checks passed.")
