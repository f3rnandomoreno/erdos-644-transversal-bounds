"""Finite controls for the graded-sum obstruction and the prefix calculation."""
from itertools import product, permutations, combinations_with_replacement
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
rows = set(range(1,8))
caps = {v: {u for u in rows if (u&v).bit_count()%2} for v in rows}
x0 = [set(map(int, str(i))) for i in [57,367,1256,4567]]
z0 = [set(map(int, str(i))) for i in [237,1346,2345,1247]]
def layer(q):
    X = x0 + [caps[v] for v in rows if v%2]*(q-1)
    Z = z0 + [caps[v] for v in rows if not v%2]*(q-1)
    assert (len(X),len(Z)) == (4*q,3*q+1)
    for S in X+Z: assert any(S <= c for c in caps.values())
    for i in rows:
        a,b = (sum(i in S for S in V) for V in (X,Z))
        assert a%2 == 1 and a+b == 4*q+(i==7)-(i==1)
        if i==1: assert b<len(Z)
        if i==7: assert b>0
for q in range(1,51): layer(q)
for A,B in combinations_with_replacement(caps.values(),2): assert A|B != rows
pairs = set()
for p in permutations(rows):
    if all({p[u-1] for u in A} in caps.values() for A in caps.values()): pairs.add((p[0],p[6]))
assert len(pairs) == 42
print("Parity template q=1..50, all 42 oriented pairs, all cap pairs OK")
tests=0
for L in range(1,6):
    for seq in product(range(3), repeat=2*L):
        N=[0]*3
        out=[]
        for j in (1,2):
            for x in seq[L*(j-1):L*j]: N[x]+=1
            for x,count in enumerate(N): out += [x]*((count+L-1)//L-out.count(x))
            assert len(out)<=j+2
            assert all(L*out[:j+2].count(x)>=count for x,count in enumerate(N))
        tests+=1
print(tests,"prefix controls, 3 masks and two groups, L=1..5 OK")

# Distributions along one chain. Allow 4 observed signatures, 3 clone groups.
def compositions(k,m):
    if m==1:
        yield (k,)
    else:
        for i in range(k+1):
            for tail in compositions(k-i,m-1):yield (i,)+tail
m=4
count=0
for L in range(1,5):
    for seq in product(list(compositions(L,m)),repeat=3):
        assigned=[]
        needs=[0]*m
        for j,g in enumerate(seq,1):
            needs=[n+v for n,v in zip(needs,g)]
            for v,n in enumerate(needs):
                assigned.extend([v]*((n+L-1)//L-assigned.count(v)))
            assert len(assigned)<=j+m-1
            assert all(assigned[:j+m-1].count(v)*L>=n for v,n in enumerate(needs))
        count+=1
print(count,'prefix controls for three clone groups and four possible signatures')

# Check the rank extension on all nonempty shifted families on two short
# chains, with a direct transversal computation and a direct test of P_3.
from itertools import combinations

def layer(vertices, q):
    return [frozenset(s) for s in combinations(vertices, q)]

def shifted(H, chains):
    for e in H:
        for chain in chains:
            for j, v in enumerate(chain):
                if v in e:
                    for u in chain[:j]:
                        if u not in e and (e - {v}) | {u} not in H:
                            return False
    return True

def tau(H, vertices):
    for size in range(len(vertices) + 1):
        for S in layer(vertices, size):
            if all(S & edge for edge in H):
                return size
    raise AssertionError("unhittable family")

def P3(H):
    # Three nonempty edges fail the two-point test exactly if disjoint.
    return all(a & b or b & c or c & a for a, b, c in combinations(H, 3))

cases = 0
for cut in range(1, 4):
    V = list(range(4))
    chains = [V[:cut], V[cut:]]
    for q in range(1, 5):
        original = layer(V, q)
        for mask in range(1, 1 << len(original)):
            H = {e for i, e in enumerate(original) if mask >> i & 1}
            if not shifted(H, chains) or not P3(H):
                continue
            t = tau(H, V)
            for K in (q, q+1, q+2):
                U = list(range(max(4, K+t-1)))
                J = {e for e in layer(U, K) if any(f <= e for f in H)}
                assert shifted(J, [chains[0]+U[4:], chains[1]])
                assert P3(J) and tau(J, U) == t
                cases += 1
print(cases, "rank extensions on two chains OK")
