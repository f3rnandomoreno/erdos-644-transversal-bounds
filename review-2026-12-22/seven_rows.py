"""Erdos 644 / dyag9m. Exact Section 8 transfer to Lemma 11. Python 3.10+."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")

# L10 in x,b,d,epsilon. Close the box and intersect with sum = 33.
# At most one coordinate can be off its endpoints at a vertex,
# since otherwise we can perturb two in opposite directions.
box = [(F(19,2),F(49,5)), (F(83,10),F(71,5)), (F(83,10),F(40,3)), (F(0),F(2,3))]
assert 33-box[3][1]-box[0][1]-max(box[1][1],box[2][1]) > F(83,10)

def profiles():
    for free in range(4):
        for other in product(*(box[j] for j in range(4) if j!=free)):
            r = 33-sum(other)
            if box[free][0] <= r <= box[free][1]:
                yield other[:free] + (r,) + other[free:]

def cuts(h,a,q):
    # Coordinates B, E, W. An anchor meets exactly the two nonopposite
    # doubles and its own private region. Use the published left sides.
    s = sum(h)+sum(a)
    w = [sum(h)-h[i]+a[i] for i in range(3)]
    order = [2,0,1]
    return ([s] + [2*h[i]+sum(a)-a[i] for i in order]
            + [s+w[i]-h[i]+q[i] for i in order])

def targets(M,k,K):
    Q = 2*M-k
    return [3*M-K] + [Q]*3 + [2*Q]*3

def check():
    vertices = sorted(set(profiles()))
    assert vertices
    mu = F(47,5)
    worst = [None]*7
    tested = 0
    missing_gap = swapped = False
    for x,b,d,eps in vertices:
        K = 75-x-b-d
        assert K == 42+eps
        qB,qE,qW = q = (25-x-b,25-x-d,25-b-d)
        assert qB == d-8+eps and qE == b-8+eps
        assert min(q)>=0 and max(qB,qE)<7
        u,v,vp = x+4-mu,(mu+qB-qE)/2,(mu-qB+qE)/2
        assert 0<u<x and 0<v<8<d and 0<vp<8<b
        assert v+vp == mu and u+v+vp+qB+qE == K-21
        rhs = targets(21,25,K)
        table = [K-21-mu+8,x+F(31,5)+eps,mu+qB,mu+qE,
                 2*K-75+16,2*(K-21)-mu,2*(K-21)-mu]
        # Clipped traces form a pentagon times three intervals.
        # All listed vertices depend affinely on the profile.
        hull = [(0,0),(v,0),(v,8-v),(8-vp,vp),(0,vp)]
        for (hB,hE),hW,aB,aE in product(hull,(0,u),(0,qB),(0,qE)):
            lhs = cuts((hB,hE,hW),(aB,aE,0),q)
            for i,(l,c,r) in enumerate(zip(lhs,table,rhs)):
                assert l<=c<=r, (x,b,d,eps,i,l,c,r)
                worst[i] = min(worst[i],r-l) if worst[i] is not None else r-l
            tested += 1
        # Negative controls for relaxed constraints (not hypergraphs).
        missing_gap |= cuts((v,vp,u),(qB,qE,0),q)[0] > rhs[0]
        swapped |= any(l>r for l,r in zip(cuts((vp,0,u),(qB,qE,0),q),rhs))
    assert missing_gap and swapped
    # Restoring h_W adds <1 point times a coefficient, while M-21N>=1.
    error = cuts((0,0,1),(0,0,0),(0,0,0))
    assert error == [1,2,0,0,0,2,2]
    # The affine slope is independent of k and K. The trace error
    # itself is strictly smaller than its coefficient when nonzero.
    gains = [y-x for x,y in zip(targets(21,25,42),targets(22,25,42))]
    assert gains==[3,2,2,2,4,4,4]
    assert all(c<=gain for c,gain in zip(error,gains))
    assert len(vertices)==8 and tested==320
    assert worst == [F(1,15),F(1,3),F(8,5),F(11,15),F(23,3),F(1,15),F(1,15)], worst
    print("Profiles:",len(vertices),"| trace vertices with multiplicities:",tested)
    print("Min slack (22; 23 W,B,E; 24 W,B,E):",*worst)
    print("Rounding coefficients:",*error)
    print("Rejected: gap removed, v and v' exchanged.")

if __name__ == "__main__":
    check()
