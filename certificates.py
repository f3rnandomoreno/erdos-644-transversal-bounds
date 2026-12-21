"""Check arithmetic leading to Corollary 10 using nonnegative rational certificates.

Run with Python 3.10+ and no dependencies. All unknowns are nonnegative.
Rows encode E <= 0 or E < 0. H stands for the constant 1. Z is a common
strict margin with Z <= H. A solution with Z > 0 could be scaled by 1/H.
For each system we verify a nonnegative combination of the original rows
that dominates Z entrywise. Such a combination would imply Z <= 0.
The derivation does not assume that each branch is individually reachable.
This script is independent of arithmetic.py and uses no SMT solver.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product


class Exp(dict):
    def __add__(self, x):
        x = x if isinstance(x, Exp) else Exp(H=x)
        return Exp((i, self.get(i, 0) + x.get(i, 0)) for i in self.keys() | x.keys())

    __radd__ = __add__

    def __mul__(self, c):
        return Exp((i, c*a) for i,a in self.items())

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return (-self) + x

    def __le__(self, x):
        return self - x, False

    def __lt__(self, x):
        return self - x, True

    def __ge__(self, x):
        return x - self, False

    def __gt__(self, x):
        return x - self, True


def variables(names):
    return [Exp({i:1}) for i in names.split()]


def subtract(a, c, b):
    if not c:
        return a
    r = a.copy()
    for j,u in b.items():
        v = r.get(j,0) - c*u
        if v:
            r[j] = v
        else:
            r.pop(j, None)
    return r


counts = Counter()


def infeasible(name, premises):
    columns = ["Z", "H"] + sorted(set().union(*(e.keys() for e,_ in premises)) - {"H"})
    original = [e+Exp(Z=int(strict)) for e,strict in premises]
    original.append(Exp(Z=1, H=-1))
    n = len(columns)
    base = [n+i for i in range(len(original))]
    rows = [{j:F(e[c]) for j,c in enumerate(columns) if e.get(c)} for e in original]
    for f,b in zip(rows,base):
        f[b] = F(1)
    objective = {0:F(1)}
    # Homogeneous simplex with Bland’s rule. Slack columns store the certificate.
    while True:
        j = min((j for j,v in objective.items() if v>0), default=None)
        if j is None:
            break
        i = min((i for i,f in enumerate(rows) if f.get(j,0)>0),
                key=lambda i:base[i], default=None)
        if i is None:
            v = {j:1}
            v.update({b:-r.get(j,0) for b,r in zip(base,rows)})
            assert v[1] >= v[0] > 0
            witness = {c:F(v.get(k,0))/v[1] for k,c in enumerate(columns)}
            raise AssertionError((name, witness))
        p = rows[i][j]
        pivot = {k:a/p for k,a in rows[i].items()}
        objective = subtract(objective, objective[j], pivot)
        rows = [subtract(f,f.get(j,0),pivot) if l != i else pivot for l,f in enumerate(rows)]
        base[i] = j
    # Verify the certificate against the original rows, outside the simplex.
    weights = [-objective.get(n+i,0) for i in range(len(original))]
    assert min(weights) >= 0
    for c in columns:
        total = sum(a*e.get(c,0) for a,e in zip(weights,original) if a)
        assert total >= int(c == "Z")
    counts[name] += 1


def implies(name, data, goals):
    for e,strict in goals:
        infeasible(name, data + [(-e, not strict)])


def profiles():
    p,q,r,h,a,b,d = variables("p q r h a b d")
    s = p+q+r
    data = [p>=q,q>=r,p<=F(254,3),q<=F(127,2),h<=p,a<=187-q-r,
             b<=187-p-r,d<=187-p-q,h+a+b+d<=187]
    for x,y,z,u,v,w in [(p,q,r,a,b,d), (q,r,p,b,d,a), (r,p,q,d,a,b)]:
        implies("Three products", data+[p<=30], [x+u+y+v<=314, x+u+z+w<=314,
                2*(x+u)+y+v+z+w+x <= 628])
    excess = p+a-157
    for region in ([s<=157,h<=0,b<=30+q], [s>=157,h<=s-157,s<=2*p+30]):
        base = data+[p>30]+region
        implies("Middle intersection",base,[h+q+b<=157,h+r+d<=157])
        implies("Middle intersection",base+[h>0],[187+p+2*h+b+d<471])
        implies("Middle intersection",base+[excess>0],[s+h+b+d+2*excess<=314,
                187+2*p+h+b+d+excess<=471])
        for l,m,u,v in [(q,r,b,d),(r,q,d,b)]:
            implies("Asymmetric excess",base+[excess>0,h+l+u+excess>157],
                    [p+m+v<=157,2*p+m+v+a<=314,187+2*p+h+b+d<=471])
    x,y,z = variables("x y z")
    free = [x>F(254,3), x>=y, y>=z, 2*x+y<=217]
    m = 217-2*x
    implies("Unrestricted minimum",free,[x-y>37,y<F(143,3)])
    implies("Unrestricted minimum",free+[x>=97+y,b<=m,d<=m,a<=x+30],
            [x+y+z<157,x+a+y+b<=314,x+a+z+d<=314,3*x+2*a+y+b+z+d<=614])
    for branch in ([x<97],[x>=97,h+b<=m]):
        implies("Unrestricted minimum",free+[x<97+y,a<=217-x-y,h+b<=187-x]+branch,
                [187-x+z<157,h+y+b<157,2*x+a<314,187+2*x+h+b<471])
    base = [2*x+y<=217,x>=y,y>F(127,2),z<x+y-97,h<120-x,a<=187-x-z,
            a+h<=187-x,z<=x-30]
    implies("Positivity of g",base+[y+z+h<=157],
            [187+x+h<=314,2*y+z+h+a<=314,187+x+y+h+a<=471])
    implies("Positivity of g",base+[y+z+h>157],
            [y+a<=157,z+h<=157,187+x+h<=314])


def orientation():
    l,i,z,h,c,a,b = variables("l i z h c a b")
    base = [l>67,i>67,l<74,i<74,z>i-30,z<i+l-97,i+l<=F(434,3),
            c>=i,c<=217-l-i,l+z+h<=150,a<=187-l-z,b<=30+z]
    implies("Orientation",base,[a<F(254,3),b<F(254,3),l+a+b<=217])
    implies("Orientation",base+[a>F(127,2),b<l+a-97],
            [z+b<=157,i+a<=157,l+187-i-z<=157,187+i+b<=314])
    implies("Orientation",base+[b>F(127,2),a<l+b-97],
            [l+h+a<=157,c+b<=157,187+c+a<=314,2*l+h+187-b<=314,374+l+c-b<=471])


def cross_tests():
    X,Y,w,C,D,R,Cp,Dp,S = variables("X Y w C D R Cp Dp S")
    p,q,i,j,o = variables("p q i j o")
    x,y,z = 67+X,67+Y,37+X+Y-w
    g,gp = Y-w,X-w
    J,Jp = 16-2*X-Y,16-X-2*Y
    h,c,a = 53-X-D,x+C,67+D-R
    hp,cp,ap = 53-Y-Dp,y+Cp,67+Dp-S
    u,v,d = 187-y-z,187-x-z,187-x-y
    zero = Exp()
    # Before the disjunction from the three covers.
    base = [Y<=X,w>0,w<Y,2*X+Y<=16,C<=J,D+C>=J,R>=C,D<=J+w+R,
            Cp<=Jp,Dp+Cp>=Jp,S>=Cp,Dp<=Jp+w+S,
            h>=0,a>=0,hp>=0,ap>=0,p>=x,q<y+p-97,i<=q,o<=v,q+o<=187-p]
    for ell,sign in [(zero,D>=Y),(Y-D,D<Y)]:
        b0 = base+[sign,p<=217-x-y+ell,j<=g+ell]
        implies("F loads", b0, [x+u+g+j<=157,y+v+g<=157,z+d+i<=157,
                x+u+j<=157,y+o+j<=157,z+q<=157,q<53-X+ell])
        # Use the load inequalities directly, before replacing j by its maximum.
        b1 = b0+[x+y+u+2*g+j+q-i+a>314, x+y+u+2*g+j+q-i+o>314, y+i+j+o>157]
        for alternative in (x+q+j>127,i+2*j+o>97):
            b2 = b1+[alternative]
            implies("Bounds for X and o", b2,[X<7,o>=51])
            b3 = b2+[X<7,o>=51,y+z+h>150,x+z+hp>150]
            for K,sign_k in [(zero,X<=2*Y),(X-2*Y,X>2*Y)]:
                lam,lp = 7-Y+w-K,7-X+w
                alpha,alphap = 157-x-u-lam,157-y-v-lp
                # No use of T or T-prime in the manuscript.
                bG,bI = y+a+2*g+h-x-67,x+ap+2*gp+hp-y-67
                b4 = b3+[sign_k]
                implies("Cross queries", b4,[lam>0,lp>0,lam<=7-g,lp<=7-gp,
                        alpha>=g+gp,alphap>=gp+g,alphap>=gp+j,alpha<z,alphap<z,
                        y+v+g<157,x+u+gp<157,q<=53,h<=53,hp<=53,v<=83,u<=83])
                def options(x0,m,n,e,b,l):
                    return [n-m>=x0-30,n+b>=127,m+e<=60+b-l,n+e<=F(247,2)-l]
                I = options(x,hp,cp,ap,bG,lam)
                G = options(y,h,c,a,bI,lp)
                A = options(y,q,p,o,bI,lp)
                for failed in (G[0],I[0],A[3]):
                    infeasible("G1, I1, F4",b4+[failed])
                for fi,gi,ii in product(range(3),range(1,4),range(1,4)):
                    if gi!=3 and ii!=3:
                        continue
                    infeasible("G4 or I4", b4+[A[fi],G[gi],I[ii]])
                for gi,ii in product((1,2),repeat=2):
                    implies("Gap", b4+[G[gi],I[ii]],[y>68,X+Y>=7+2*w])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    profiles()
    orientation()
    cross_tests()
    for title, n in counts.items():
        print(f"{title:<28} {n:>4}")
    print("Verified rational certificates:", sum(counts.values()))

    # A reachable strict point rules out an incompatibility certificate.
    # Dropping strictness in a contradictory pair makes equality feasible.
    x, = variables("x")
    for item in ([x < 7, x > 6], [x <= 7, x >= 7]):
        try:
            infeasible("control", item)
        except AssertionError as error:
            name, witness = error.args[0]
            assert name == "control"
            assert witness["H"] == 1 and witness["Z"] > 0
            assert all(sum(a*witness[c] for c,a in e.items()) + strict*witness["Z"] <= 0
                       for e,strict in item)
        else:
            raise AssertionError("Feasible control incorrectly excluded")
    print("Both feasibility controls passed.")
