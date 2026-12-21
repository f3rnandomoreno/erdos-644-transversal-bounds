"""Exact arithmetic audit for the 157/187 bound on transversal numbers under P7.

To run with Python 3.8+:
    python -m pip install z3-solver==5.5.0.0
    python -I -B arithmetic.py
The script needs no other third-party packages, local modules or data files.
Each labelled implication first requires satisfiable hypotheses and then
refutes the negation with exact rational arithmetic. A negative control
requires a rational counterexample. These witnesses represent scalar data.
Combinatorial inputs are the existence, avoidance and incidences of the
named replies, minimality, and the impossibility of covering all anchor pairs.
The final colour assignment and pair coverage are separate combinatorial lemmas.
The variable k denotes normalized edge size 187 until the integer rounding tests.
"""
from collections import Counter
from importlib.metadata import version
from itertools import combinations

from z3 import (
    And, If, Implies, Ints, Not, Or, RealVal, Reals, Solver, SolverFor,
    is_true, sat, simplify, unsat,
)


counts = Counter()


def r(s):
    if not isinstance(s, str):
        raise TypeError("Pass decimal constants as strings")
    return RealVal(s)


def smaller(x, y):
    return If(x <= y, x, y)


def larger(x, y):
    return If(x >= y, x, y)


def pos(x):
    return larger(x, 0)


def solve(label, assumptions, integers=False):
    solver = Solver() if integers else SolverFor("QF_LRA")
    solver.add(*assumptions)
    result = solver.check()
    if result != sat:
        raise AssertionError((label, "premises", result))
    return solver


def prove(label, assumptions, *claims, integers=False):
    if not claims:
        raise ValueError(label)
    solver = solve(label, assumptions, integers)
    solver.add(Not(And(*claims)))
    result = solver.check()
    if result == sat:
        model = solver.model()
        raise AssertionError((label, model, [c for c in claims if not is_true(model.eval(c, model_completion=True))]))
    if result != unsat:
        raise AssertionError((label, result))
    counts["implications"] += 1
    print("PASS", label)
    return list(claims)


def negative(label, assumptions, false_claim, *measurements):
    solver = solve(label, [*assumptions, Not(false_claim)])
    model = solver.model()
    counts["controls"] += 1
    # Print the complete model so a reader can replay a negative control.
    print("DETECTED", label)
    print("  witness:", ", ".join(f"{symbol}={model[symbol]}" for symbol in
                                sorted(model.decls(), key=lambda decl: decl.name())))
    print("  measurements:", ", ".join(
        f"{simplify(x)} = {model.eval(x, model_completion=True)}" for x in measurements))


k, t = r("187"), r("157")
f, H, Q, P = k-t, 2*k-t, 2*t-k, 3*t-2*k
L, delta = P-f, 6*t-5*k
M, trace_cap = H-3*L, 4*f-L
threshold, cutoff = Q/2, 2*Q/3
orient = 5*f


def star(*sizes):
    return sum(sizes)-t < sum(pos(2*v-Q) for v in sizes)


def middle(*sizes):
    u, v, w = sizes
    return Or(u > cutoff, v > cutoff, w > cutoff,
              And(u > threshold, v > threshold),
              And(v > threshold, w > threshold),
              And(w > threshold, u > threshold))



def capacities():
    # Send the two restricted amounts to the unshared blocks first.
    a,b,c,u,v,free = Reals("a b c u v free")
    starting = [0 <= a, a <= t, 0 <= b, b <= t, 0 <= c, c <= t,
                0 <= u, 0 <= v, 0 <= free, a+b+u <= 2*t, a+c+v <= 2*t,
                a+b+c+u+v+free <= 3*t]
    left, right = smaller(t-b,u), smaller(t-c,v)
    loads = [a+u-left+v-right, b+left, c+right]
    prove("Three-block capacity rule", starting,
          *(z <= t for z in loads), sum(loads)+free <= 3*t)
    p,q,s,h,d = Reals("p q s h d")
    rest = k-q-s-a
    basic = [0 <= p, 0 <= q, 0 <= s, 0 <= h, h <= p,
             0 <= a, 0 <= b, 0 <= d, rest >= 0]
    row1 = [q+h+b,s+h+d,p+a]
    row2 = [q+s+h+d,p+a,q]
    row3 = [s+h+d,p+a,q+b]
    prove("Load identities for rows I, II and III", basic,
          sum(row1)+rest == k+p+2*h+b+d,
          row2[0]+row2[1]+rest == k+p+h+d,
          row2[0]+row2[2]+b == 2*q+s+h+d+b,
          sum(row2)+rest+b == k+q+p+h+d+b,
          row3[0]+row3[1]+q+rest == k+p+h+d)
    # The surplus of the overflowing product goes into two blocks.
    surplus = p+a-t
    separate = [0 <= p, p < t, p+a > t, u >= 0, v >= 0,
                p+a+larger(u,v) <= 2*t, 2*(p+a)+u+v+p <= 4*t]
    prove("One overflowing product", separate, 0 <= surplus, surplus <= a,
          u+surplus <= t, v+surplus <= t, u+v+2*surplus+p <= 2*t)


def initial():
    p, q, s, h, a, b, d = Reals("p q s h a b d")
    sig = p+q+s
    sizes = [p, q, s]
    privates = [k-sig+v for v in sizes]
    profile = [v >= 0 for v in sizes + privates]
    prove("Cyclic assignment", profile + [sig >= 3*k-2*t],
          (sig+sum(privates))/2 == (3*k-sig)/2, (3*k-sig)/2 <= t)

    # Start at the three lower bounds and fill the remaining quota in order.
    caps = profile + [v <= Q for v in sizes]
    quota = sig-t
    pieces = [pos(2*v-Q) for v in sizes]
    room = quota-sum(pieces)
    bad = caps + [room >= 0]
    for j in range(3):
        extra = smaller(room, sizes[j]-pieces[j])
        pieces[j] = pieces[j]+extra
        room = room-extra
    arms = [v+priv+sum(pieces)-z for v, priv, z in zip(sizes, privates, pieces)]
    prove("Star assignment", bad, sig-sum(pieces) == t,
          *(And(0 <= z, z <= v, load <= t)
            for v, z, load in zip(sizes, pieces, arms)))
    allowed = caps + [star(*sizes)]
    prove("Three large contacts", allowed + [v > threshold for v in sizes],
          sig > 3*Q-t)
    prove("Two large contacts", allowed + [p > threshold, q > threshold, s <= threshold],
          s < p+q-P)
    prove("One large contact", allowed + [p > threshold, q <= threshold, s <= threshold],
          q+s < p+f)

    # Keep the order q>=s for the query. Drop it only in the overflow fallback.
    low = [p >= q, p >= s, q >= 0, s >= 0, p <= cutoff,
           q <= threshold, s <= threshold, star(*sizes)]
    low += prove("Middle contact lemma, profile", low,
                 sig <= larger(t, 2*p+f), q+s < t, p < t,
                 sig+privates[1] == k+q)
    traces = [0 <= h, h <= p, 0 <= a, a <= privates[0], 0 <= b, b <= privates[1],
              0 <= d, d <= privates[2], a+b+d+h <= k]
    small = low + traces + [p <= f, h == 0]
    loads = [p+a, q+b, s+d]
    prove("Three small products", small, sig < t,
          *(sum(loads)-v <= 2*p+k for v in loads), 2*p+k < 2*t,
          *(sum(loads)+v+u <= 3*p+2*k for u, v in zip(sizes, loads)), 3*p+2*k < 4*t)
    # sigma<t gives b<=f+q by the cut. For sigma>=t this follows from b<=k-p-s.
    unordered = low + traces + [p > f, h <= pos(sig-t), Implies(sig < t, b <= f+q)]
    negative("Dropping the order before the query", unordered,
             h+s+d <= t, p, q, s, h+s+d)
    queried = unordered + [q >= s]
    queried += prove("First two loads", queried,
                     b <= f+q, h+q+b <= t, h+s+d <= t)
    prove("Row I", queried + [h > 0, p+a <= t],
          k+p+2*h+b+d <= 3*k-sig+2*h,
          3*k-sig+2*h <= 3*k+sig-2*t, 3*k+sig-2*t < 3*t)
    over = queried + [p+a > t]
    ell = p+a-t
    extra = k-q-s-a
    l1, l2, l3 = h+q+b+ell, h+s+d+ell, p+a-ell
    prove("Overflow, joint capacities", over,
          0 <= ell, ell <= a, l3 == t, l1+l2+p-h == sig+h+b+d+2*ell,
          sig+h+b+d+2*ell <= 3*p+2*f, 3*p+2*f <= 2*t,
          l1+l2+l3+p-h+extra == k+2*p+h+b+d+ell,
          k+2*p+h+b+d+ell <= 3*p+H, 3*p+H <= 3*t)
    # Discard the asymmetric cut b<=f+q when interchanging the sides.
    failed = low + traces + [p+a > t, h+q+b <= t, h+q+b+ell > t]
    prove("Overflow, individual failure on either side", failed,
          d < p+q-Q, p+s+d < p+sig-Q, p+sig-Q <= larger(p+f, 3*p+f-Q),
          larger(p+f, 3*p+f-Q) <= t, 2*p+s+d+a <= k+2*p-q+d,
          k+2*p-q+d < 3*p+2*f, 3*p+2*f <= 2*t, k+2*p+h+b+d < 3*t)
    negative("Increasing the middle-lemma cutoff by 1/100",
             [p == cutoff + r(".01")], 3*p+2*f <= 2*t, 3*p+2*f, 2*t)


def improvement(label, assumptions, a, b, c, x, y, z):
    """The new candidate is admissible and has a strictly lower (middle, max, min)."""
    largest = larger(a,larger(b,c))
    smallest = smaller(a,smaller(b,c))
    mid = a+b+c-largest-smallest
    prove(label, assumptions, largest <= cutoff,
          Or(mid < y, And(mid == y, largest < x),
             And(mid == y, largest == x, smallest < z)))


def minima():
    x, y, z, m, a, b, d, h = Reals("x y z m a b d h")
    profile = [x >= y, y >= z, z >= 0, x+y <= k]
    prove("Unrestricted improvement", profile + [2*x+y > H],
          x > 0, y <= k-x, 2*k-2*x-y < t)
    prove("Other smaller pair", profile + [2*x+y <= H, 0 <= m, m < x, 2*x+m > H],
          m < t, 2*k-2*x-m < t)
    for tag, old, lower in [("selected pair",y,[]), ("another smaller contact",m,[0<=m,m<x])]:
        assumptions = profile+lower+[2*x+old>H,0<=a,a<x,0<=b,b<x]
        high = larger(old,larger(a,b))
        low = smaller(old,smaller(a,b))
        mid = old+a+b-high-low
        prove("Global lexicographic descent at "+tag, assumptions,
              Or(high<x, And(high==x, mid<y), And(high==x, mid==y, low<z)))
    bounded = profile + [2*x+y <= H]
    big = bounded + [x >= cutoff]
    big += prove("Large maximum", big, y <= H-2*cutoff, x-y > f,
                 x-z > f, x < t)
    margin = H-2*x
    cap = smaller(margin, x-P)
    line = 5*x+2*f+2*margin+2*cap
    peak = (H+P)/3
    huge = big + [x >= P+y]
    prove("Largest maximum, query and capacities", huge,
          margin <= H-2*P, y <= cap, z <= cap, x+y+z < t,
          t-x-y-z <= k-y-z, k-y-z-(t-x-y-z) == x+f, k-x < x,
          2*margin < t, 2*x+f+2*margin < 2*t,
          line <= 5*peak+2*f+4*(peak-P), 5*peak+2*f+4*(peak-P) < 4*t)
    prove("Largest maximum, separate products", huge + [a <= x+f, b <= margin, d <= margin],
          x+a+larger(y+b, z+d) <= 2*x+f+2*margin, 2*(x+a)+y+b+z+d+x <= line)
    rest = big + [x < P+y]
    prove("Remaining large maximum, query", rest, k-x+z < t, t <= 2*k-x-y,
          k-y-z-(t-(k-x+z)) == H-x-y)
    prove("Remaining large maximum, minimality forces a>=x",
          rest+[0<=h,h<x,a>=0,a<x], larger(y,larger(h,a)) < x)
    prove("Remaining large maximum, loads", rest + [x <= a, a <= H-x-y,
          h+b <= k-a, Implies(h+b < x, 2*x+h+b <= H)],
          h+y+b <= k-x+y, k-x+y < t, 2*x+a <= H+x-y,
          H+x-y < 2*t, k+2*x+h+b <= 3*t)
    # Pick the least (y,x,z) among triples whose largest contact is <= cutoff.
    # A lexicographic global minimum just provided at least one such triple.
    chosen = profile + [x <= cutoff, middle(x,y,z)]
    chosen += prove("Middle contact at the selected minimum", chosen, y > threshold)
    equal = [a >= 0, b >= 0, 2*a <= H-y, 2*b <= H-y]
    prove("Improvement at y", chosen+equal+[2*x+y > H, star(y,a,b)],
          a < x, b < x, Or(a <= threshold, b <= threshold), (t-y)/2 <= k-y)
    improvement("Selected minimum improves at y", chosen+equal+[2*x+y>H, star(y,a,b)],
                y,a,b,x,y,z)
    # For any hypothetical m in (60,y), the cut yields a profile with
    # largest contact <= cutoff and second contact <= m, contradicting selection.
    cut = [2*f < m, m < y, a >= 0, b >= 0, 2*a <= H-m, 2*b <= H-m]
    cut += prove("Gap cut: largest contact admissible", chosen+cut,
                 0 <= (t-m)/2, (t-m)/2 <= k-m, m+a+b <= H,
                 a < cutoff, b < cutoff)
    prove("Gap cut: second contact at most m", chosen+cut+[middle(m,a,b),star(m,a,b)],
          Or(a <= m, b <= m))
    bounded += prove("Minimum after excluding large maxima", bounded + [x <= cutoff, middle(x,y,z)],
                     y > threshold, x <= Q)
    prove("Small third contact", bounded + [star(x,y,z)],
          z < x+y-P, x+y <= 2*H/3, x < r("76.75"))
    negative("Making the profile bound strict",
             bounded + [star(x,y,z)], 2*x+y < H, x, y, z)


def replies():
    x, y, z, h, c, a = Reals("x y z h c a")
    d0, u, v = k-x-y, k-y-z, k-x-z
    g, gp = f+z-x, f+z-y
    base = [x >= y, y > threshold, 2*x+y <= H, z >= 0, z < x+y-P]
    # The first mark and an optional cut in U precede the extra point.
    prove("First query", base,
          x < r("76.75"), x+y <= 2*H/3, 0 <= d0, 0 <= u, 0 <= v,
          pos(g) <= z, pos(-g) <= u, y+d0+z-pos(g)+pos(-g) == t,
          u+pos(g)-pos(-g) == H-x-y)
    first = base + [0 <= h, h < x, 0 <= c, c <= H-x-y]
    first += prove("First contact bounds", first, h <= Q, c <= Q, y+h+c <= H)
    first.append(star(y, h, c))
    prove("First reply: one new contact is below y", first,
          Or(h <= threshold, c <= threshold))
    improvement("G minimum", first+[c<x], y,h,c,x,y,z)
    reverse = base+[0<=h,h<y,0<=c,c<y]
    improvement("I minimum", reverse, x,h,c,x,y,z)
    first.append(c >= x)  # Minimality.
    first += prove("First reply", first, h < y+c-P, y+c-P <= 4*f-x)
    nonpositive = first + [g <= 0, 0 <= a, a <= v, h+c+a <= k]
    prove("Nonpositive g, row II", nonpositive + [y+z+h <= t],
          x+c <= H-y, H-y < t, y < t, k+x+h <= k+4*f, k+4*f < 2*t,
          2*y+z+h+a <= 2*y+z+k-x, 2*y+z+k-x <= k+y+z, y+z < H-P,
          k+y+z < 2*t, k+x+y+h+a <= 2*k+y, 2*k+y < 3*t)
    prove("Nonpositive g, row III", nonpositive + [y+z+h > t],
          z > t-4*f+x-y, y+a < orient, z+h <= 4*f, x+c < t, k+x+h < 2*t)

    base += [g > 0]  # The two preceding assignments exclude g<=0.
    prove("First marks in both orientations", base, L < y, x < 75,
          z > x-f, x+y-P <= r("143")/3, g <= gp, gp < 8, gp <= z)
    for label, i, l in [("G", x, y), ("I", y, x)]:
        mark = f+z-i
        query = base + [0 <= h, h < i, i <= c, c <= H-l-i]
        prove(label+" query and first reply", query + [star(l,h,c)],
              l+d0+z-mark == t, k-l-z+mark == H-i-l,
              h+l+c <= H, c <= Q, h < l+c-P, l+c-P <= 4*f-i)


def orientation(facts):
    # The improved bound X<7 comes only after the three assignments for F.
    base = [0<w, w<Y, Y<=X, 2*X+Y<=16, X<7,
            x<=c, c<=H-x-y, y<=cp, cp<=H-x-y, 0<=h,h<x,0<=hp,hp<y]
    prove("Inputs carried into the orientation", facts, *base)
    a1, b1 = Reals("a1 b1")
    for label, i, l in [("G", x, y), ("I", y, x)]:
        hh, cc = (h,c) if label=="G" else (hp,cp)
        trial = base + [l+z+hh <= orient, 0 <= a1, a1 <= k-l-z,
                         0 <= b1, b1 <= f+z]
        trial += prove(label+" orientation query", trial,
                       l+z+hh < t, k+z >= t, k-(t-z) == f+z,
                       l < cutoff, a1 < cutoff, b1 < cutoff, l+a1+b1 <= H)
        trial += [middle(l,a1,b1), star(l,a1,b1)]
        trial += prove(label+" orientation dichotomy", trial, (a1 > threshold) != (b1 > threshold))
        prove(label+" orientation, row III", trial + [a1 > threshold],
              b1 < l+a1-P, l+a1-P <= 3*f-z, z+b1 <= 3*f, i+a1 <= k+f-l,
              z+b1 < t, i+a1 < t, l+k-i-z < t, k+i+b1 <= k+4*f)
        prove(label+" orientation, row II", trial + [b1 > threshold],
              a1 < l+b1-P, l+b1-P <= l+z-L, l+hh+a1 <= l+orient-L,
              l+orient-L < t, cc+b1 <= H-l-i+f+z,
              H-l-i+f+z < orient, cc+a1 <= H-i+z-L,
              H-i+z-L < Q, k+cc+a1 < 2*t,
              2*l+hh+k-b1 < l+orient-z+k-threshold,
              l+orient-z+k-threshold < 2*t,
              2*k+l+cc-b1 <= 2*k+H-i-b1, 2*k+H-i-b1 < 3*t)


    oriented = facts + [y+z+h > orient, x+z+hp > orient]
    return oriented + prove("Orientation in offset coordinates", oriented,
                            D < delta+2*Y-w, Dp < delta+2*X-w)


# The same variables are used throughout the reduction. X,Y are offsets,
# and C,Cp stand for the excesses of the two first contacts (C_* and C_*').
X, Y, w = Reals("X Y w")
x, y, z = L+X, L+Y, 2*L-P+X+Y-w
d0, u, v = k-x-y, k-y-z, k-x-z
g, gp = f+z-x, f+z-y
J, Jp = M-2*X-Y, M-X-2*Y
C, Cp, D, Dp, R, S = Reals("C Cp D Dp R S")
h, c, a = trace_cap-X-D, x+C, L+D-R
hp, cp, ap = trace_cap-Y-Dp, y+Cp, L+Dp-S
ell = pos(Y-D)
p, q, i, j, o = Reals("p q i j o")
eta = p-x
T, Tp = delta-4*X+2*Y+2*w, delta-4*Y+2*X+2*w
K = pos(X-2*Y)


def coordinates():
    original = [x >= y, y > threshold, 2*x+y <= H, z >= 0, z < x+y-P, g > 0]
    prove("Offset identities and ranges", original,
          0 < w, w < Y, Y <= X, 2*X+Y <= M,
          X < 8, Y <= M/3, z == 37+X+Y-w,
          g == Y-w, gp == X-w, v == L+J+w, u == L+Jp+w)
    # Orientations are not assumed here.
    base = [0 < w, w < Y, Y <= X, 2*X+Y <= M]
    for label, X1, Y1, C1, D1, R1, J1, V, h1, c1, a1 in [
            ("G", X, Y, C, D, R, J, v, h, c, a),
            ("I", Y, X, Cp, Dp, S, Jp, u, hp, cp, ap)]:
        facts = [h1 >= 0, L+X1 <= c1, c1 <= H-x-y, h1 < L+Y1+c1-P,
                 h1+c1+a1 <= k, 0 <= a1, a1 <= V]
        converted = prove(label+" coordinates", base+facts,
                          0 <= C1, C1 <= J1, D1 >= 0, D1+C1 >= J1, R1 >= C1,
                          D1 <= J1+w+R1, k-h1-c1-a1 == R1-C1)
        base += facts + converted
    prove("Second query", base, d0 >= 0, d0 < x, h >= 0, h < x,
          ell == pos(h-d0), 2*g+ell <= 3*Y, 3*Y < z, z-g-ell <= z,
          y+larger(d0,h)+z-g-ell == t)
    cut = base + [p >= 0, 0 <= q, q < x, 0 <= j, j <= g+ell, p <= u+j]
    cut += prove("Second reply, upper estimates", cut, u+j <= H-x-y+ell,
                 p <= Q, q <= Q, y+p+q <= H+ell, H+ell < 3*Q-t)
    cut += [star(y,p,q)]
    prove("Second reply: one new contact is below y", cut, Or(p <= threshold, q <= threshold))
    improvement("F minimum", cut+[p<x], y,p,q,x,y,z)
    cut += [p >= x]  # Minimality.
    cut += prove("Second reply, two large contacts", cut, q < y+p-P)
    cut += [0 <= i, i <= q, 0 <= o, o <= v, p+q+o <= k, q-i <= d0]
    base = cut.copy()
    base += prove("Second reply coordinates", cut,
                  0 <= eta, eta <= J+ell, q <= trace_cap-X+ell,
                  o <= 83-2*X-Y+w, q+o <= k-x-eta,
                  0 <= i, i <= q, 0 <= j, j <= g+ell, o >= 0)
    prove("Second reply, initial loads", base,
          x+u+g+j == H-y+j, H-y+j <= H-L+Y, H-L+Y < t,
          y+v+g == H+y-2*x, H+y-2*x < t,
          z+d0+i <= 3*f+q, 3*f+q < t, x+u+j < t)
    # The two covers force each displayed strict failure of capacity.
    rhs1 = x+y+u+2*g+j+q-i+smaller(a,o)
    rhs2 = y+i+j+o
    zg, common = Reals("ZG common_V_GF")
    actual = base+[0<=zg,zg<=g,0<=common,common<=a,common<=o]
    block1,block2 = x+u+zg+j,y+common+zg
    prove("First assignment for F: loads and free remainder", actual,
          block1<=t,block2<=t,0<=q-i,block1+block2+q-i<=rhs1)
    prove("Second assignment for F: three loads", base,
          y+i+j+o==rhs2,z+d0+i<=t,x+u+j<=t)
    base += prove("Two-block inequality", base+[2*t < rhs1],
                  q+smaller(a,o) >= P-2*Y+2*w-ell+i)
    base += prove("Three-block inequality", base+[t < rhs2],
                  i+o >= 3*f-2*Y+w-ell)
    base += [2*t < rhs1, t < rhs2]
    base += prove("Combined inequality", base,
                  q+smaller(a,o)+o >= k-4*Y+3*w-2*ell,
                  q+smaller(a,o) >= P+delta+2*X-3*Y+2*w-2*ell)
    base += prove("Minimum private contact of F", base,
                  2*o >= 2*L+X-4*Y+3*w-3*ell, o >= L-3*Y, o >= 51)
    free = d0-q+i  # Private to B, outside F.
    initial = [y+o+j, z+q, x+u+j]
    prove("Third assignment for F", base, free >= 0, *(load <= t for load in initial),
          initial[1]+initial[2]+y == k+x+q+j,
          sum(initial)+y+free == 2*k+i+2*j+o)
    A, B = x+q+j > Q, i+2*j+o > P
    negative("Dropping the third F assignment", base, X < 7, X, Y, w, p, q, i, j, o)
    base += [Or(A,B)]  # Third assignment cannot fit.
    prove("Third assignment, A", base+[A], 3*Y > 7+w, X < 7)
    prove("Third assignment, B", base+[B],
          q+smaller(a,o)+o > 194-4*Y+4*w-3*ell,
          q+smaller(a,o) > 111+2*X-3*Y+3*w-3*ell)
    prove("Third assignment, B with positive ell", base+[B,ell>0], X+7+4*w < 7*Y, X < 7)
    prove("Third assignment, B with zero ell", base+[B,ell==0], 3*X < 9+3*Y-3*w, X < 7)
    base += prove("Sharp offset before orientation", base, X < 7)
    return base


def pivot():
    # m,n are the B,E contacts of the target. OW and NW have sizes d and nu.
    m, n, xx, d, nu = Reals("m n xx d nu")
    good = [0 <= xx, 0 <= m, m+xx <= k, 0 <= n, n+xx <= k,
            0 <= d, d+m+n <= k, 0 <= nu, nu <= n, k+n <= t+xx+m, m+d+nu <= t,
            k+n+d+nu <= 2*t, k+2*m+2*d <= 2*t]
    # Give this much of the double to 2 and the rest to 13.
    piece = smaller(xx, t-m-d-nu)
    l1 = n+k-xx-m+xx-piece
    l2 = m+d+nu+piece
    l3 = m+d+xx-piece
    prove("Pivot, feasible split", good,
          0 <= piece, piece <= xx, l1 <= t, l2 <= t, l3 <= t,
          0 <= k-xx-nu, l2+l3+k-xx-nu == k+2*m+2*d, l2+l3+k-xx-nu <= 2*t)
    negative("Deleting the pivot joint capacity for blocks 2 and 3", good[:-1],
             l2+l3+k-xx-nu <= 2*t, m, d, l2+l3+k-xx-nu)


def cross(base):
    pivot()
    BW, YW, ZW, VW = Reals("BW YW ZW VW")
    alternatives = {}
    # Label by the target, so G,F are tested against I, and I against G.
    tests = [("G", y,x,v,u,hp,ap,gp, h,c,a,g, X,Y,S,T,0),
             ("I", x,y,u,v,h,a,g, hp,cp,ap,gp, Y,X,R,Tp,K),
             ("F", y,x,v,u,hp,ap,gp, q,p,o,j, X,Y,S,T,0)]
    for name, xx, yy, U, V, hh, aa, gg, m, n, e, zz, A, B, loss, slope, extra in tests:
        lam = smaller(delta-gg, t-xx-U-gg-zz)
        amount = t-xx-U-lam
        bound = yy+aa+2*gg+hh+3*k-xx-4*t
        outer = k-m-n-e
        remainder = pos(outer-lam)
        prove(name+" cross query", base,
              lam == delta-A+w-extra, lam > 0, gg+zz <= amount, amount <= z, t-xx-U < z,
              outer >= 0, xx+U+amount+smaller(lam,outer) <= t,
              outer-smaller(lam,outer) == remainder,
              yy+z-amount == f+xx+lam, f+xx+lam+hh+gg <= t,
              yy+V+gg < t, aa <= V, bound == trace_cap+3*A-2*B-2*w-loss,
              m <= trace_cap, V <= k-2*L+f, m < threshold, m+V < t,
              xx < 74, m+xx <= k, n+xx <= k, f+V < k-threshold)
        reply = [0 <= YW, YW <= yy, 0 <= ZW, ZW <= z-amount,
                 YW <= BW, BW <= YW+d0, 0 <= VW, VW <= V]
        prove(name+" charge, loads", base+reply,
              YW+ZW+hh+gg <= t, yy+aa+gg <= t)
        actual_mark = Reals("actual_mark")[0]
        charge1,charge2 = yy+aa+actual_mark,YW+hh+ZW+actual_mark
        prove(name+" charge, complete load and free remainder", base+reply+[0<=actual_mark,actual_mark<=gg],
              charge1<=t,charge2<=t,0<=BW-YW,charge1+charge2+BW-YW<=yy+aa+2*gg+hh+BW+ZW)
        reply += [2*t <= yy+aa+2*gg+hh+BW+ZW, xx+BW+ZW+VW <= 3*k-2*t]
        prove(name+" charge, consequence", base+reply, VW <= bound)
        # One of the four capacity tests must fail. Relax its strict failure
        # and replace the two unknown contacts by their upper bounds.
        nu_cap = smaller(V, bound)
        failure = Or(k+n >= t+xx+m, m+remainder+nu_cap >= t,
                     k+n+remainder+nu_cap >= 2*t, k+2*m+2*remainder >= 2*t)
        dp,nu = Reals("delta_pivot nu_pivot")
        actual_fail = Or(k+n>t+xx+m, m+dp+nu>t, k+n+dp+nu>2*t, k+2*m+2*dp>2*t)
        prove(name+" passage from a failed pivot to upper bounds",
              base+[0<=dp, dp<=remainder, 0<=nu, nu<=nu_cap, actual_fail], failure)
        simple = [n-m >= xx-f, n+bound >= Q, m+e <= 2*f+bound-lam,
                  n+e <= k-threshold-lam]
        prove(name+" pivot failure", base+[failure], Or(*simple),
              Implies(remainder == 0, Or(simple[0],simple[1])),
              Implies(remainder > 0, Or(simple[0],simple[2],simple[3])))
        cases = [n-m >= 37+B, n-L-A >= loss+slope,
                 m+e <= 106+4*A-2*B-3*w-loss+extra,
                 n+e <= r("116.5")+A-w+extra]
        prove(name+" four alternatives", base, *(left == right for left,right in zip(simple,cases)))
        alternatives[name] = cases
    return alternatives["G"], alternatives["I"], alternatives["F"]


def concentration(base, G, I, F):
    for name, cases, offset, change, reserve, deficit, excess, allowance, correction in [
            ("G", G, X, T, R, S, C, J, 0), ("I", I, Y, Tp, S, R, Cp, Jp, K)]:
        lam = delta-offset+w-correction
        prove(name+" first branch excluded", base, Not(cases[0]))
        prove(name+" second branch", base+[cases[1]], excess >= deficit+change,
              reserve >= deficit+change)
        prove(name+" third branch", base+[cases[2]], lam > 0, reserve >= deficit+change+lam)
        prove(name+" fourth branch", base+[cases[3]], reserve >= r("17.5")+allowance+w-correction,
              reserve >= r("17.5"))
    A, B = x+q+j > Q, i+2*j+o > P
    prove("Fourth-branch constants", base, Jp >= X-Y, X-Y >= K, Tp >= -r("11")/3,
          Not(F[3]))
    f1 = base+[F[0]]
    prove("F1 forces B", f1, q <= 46-X-2*Y+ell, Not(A), B,
          R < 2+D-3*X+Y-3*w+4*ell)
    prove("F1, zero ell", f1+[ell==0], R < 9-3*X+3*Y-4*w, R < 9,
          R-T < 2+X+Y, 2+X+Y <= r("38")/3)
    prove("F1, positive ell", f1+[ell>0], R < 2-3*X+5*Y-3*w, R < r("38")/3,
          R-T < -5+X+3*Y, -5+X+3*Y <= r("49")/3)
    prove("F1 excludes G4 on its own", f1, Not(G[3]))
    prove("F1 excludes I4 after G", f1+[Or(*G)], S <= R-T, Not(I[3]))
    f2 = base+[F[1]]
    prove("F2 upper bound", f2, S <= 9+2*X-2*Y-2*w,
          S-Tp <= 2+2*Y-4*w)
    # Check the critical estimate before adjoining F2 and I4 together.
    imply = [2*X+Y<=16, Y<=X, S<=9+2*X-2*Y-2*w,
             S>=r("17.5")+Jp+w-K]
    prove("F2 with the I4 lower estimate", imply, 3*X+K >= r("24.5")+3*w)
    prove("F2 contradiction when K vanishes", base+[K==0], 3*X+K < 21)
    # The numerical case bounds require only the already derived F restrictions.
    posK = [K>0,X<7,0<w,w<Y,Y<=X,2*X+Y<=16]
    prove("F2 positive K, A", posK+[3*Y>7+w], 3*X+K < 28-r("14")/3)
    prove("F2 positive K, B and positive ell", posK+[7*Y>X+7+4*w],
          3*X+K < 26*X/7-2, 26*X/7-2 < 24)
    prove("F2 positive K, B and zero ell", posK+[3*X<9+3*Y-3*w],
          3*X+K < 2*X+6, 2*X+6 < 20)
    prove("F2 excludes I4 on its own", f2, Not(I[3]))
    prove("F2 excludes G4 after I", f2+[Or(*I)], R <= S-Tp, R <= r("38")/3, Not(G[3]))
    f3 = base+[F[2]]
    prove("F3, zero ell", f3+[ell==0], Not(A), B, S < -5+2*X+Y-6*w,
          S < 11, S-Tp < 11+r("11")/3, Not(I[3]))
    prove("F3, zero ell after I", f3+[ell==0,Or(*I)], R <= S-Tp, Not(G[3]))
    positive = f3+[ell>0]
    prove("F3, positive ell", positive, a >= 81-4*X-2*Y+6*w-2*ell+S,
          R+S <= -14+4*X+4*Y-6*w, R+S <= r("86")/3,
          Implies(S>=r("17.5"),R<r("17.5")),
          Implies(R>=S+T,2*S <= -21+8*X+2*Y-8*w))
    prove("F3, necessary inequality under I4", [
          2*S <= -21+8*X+2*Y-8*w, S >= r("17.5")+Jp+w-K, Jp>=X-Y],
          3*X+2*Y+K >= 28+5*w)
    prove("F3 contradiction when K vanishes", base+[K==0], 3*X+2*Y+K <= r("80")/3)
    prove("F3 contradiction when K is positive", posK, 3*X+2*Y+K == 4*X, 4*X < 28)
    prove("F3, positive ell after G", positive+[Or(*G)], Not(I[3]))
    prove("F3, positive ell after both replies", positive+[Or(*G),Or(*I)],
          R <= S-Tp, 2*R <= r("86")/3+r("11")/3, Not(G[3]))
    inputs = base+[Or(*G),Or(*I),Or(*F)]
    facts = prove("Combine the three independent rows", inputs, Not(G[3]), Not(I[3]),
                  R>=S+T, S>=R+Tp, X+Y >= delta+2*w)
    inputs += facts
    for label, assumptions in [("A",[3*Y>7+w]), ("B, positive ell",[7*Y>X+7+4*w]),
                               ("B, zero ell",[X-Y<3-w])]:
        prove("Gap endpoint under "+label, [0<w,w<Y,Y<=X,X+Y>=7+2*w]+assumptions, Y>1)
    prove("Selected second contact", inputs, y > 68)
    negative("Using only one endpoint instead of selecting the smaller", inputs,
             S-R-Tp <= X+Y-7-2*w, X, Y, w, S, R)
    return inputs


def compact(base, reverse):
    """Keep the original witness of the charge and pivot in the chosen row."""
    if reverse:
        name, X0, Y0, R0, S0, C1, slope, other_slope = "I",Y,X,S,R,C,Tp,T
        m,n,e,hh,aa = h,c,a,hp,ap
    else:
        name, X0, Y0, R0, S0, C1, slope, other_slope = "G",X,Y,R,S,Cp,T,Tp
        m,n,e,hh,aa = hp,cp,ap,h,a
    xx, yy, mark = L+X0,L+Y0,Y0-w
    U, V = k-yy-z,k-xx-z
    lam = smaller(delta-mark,t-xx-U-g-gp)
    amount = t-xx-U-lam
    ext = k-m-n-e
    remainder = pos(ext-lam)
    limit = trace_cap+3*Y0-2*X0-2*w-R0
    top = S0-R0-other_slope
    # The preferred row is chosen by its endpoint alone, with ties allowed.
    selected = base+[top <= R0-S0-slope]
    prove(name+" saved witness, first and fourth pivot tests", selected,
          ext == S0-C1, n+e > k-threshold-lam, m+remainder <= threshold,
          k+n <= t+xx+m, k+2*m+2*remainder <= 2*t, m+remainder+V <= t)
    rY,rZ,rD,rV,dp,nu = Reals("rY rZ rD rV dp nu")
    b,d = rY+rD,rZ+rV
    union = 3*k-xx-b-d
    epsilon = union-2*t
    queried = selected+[0<=rY,rY<=yy,0<=rD,rD<=d0,0<=rZ,rZ<=z-amount,
                         0<=rV,rV<=V,0<=dp,dp<=remainder,0<=nu,nu<=rV]
    prove(name+" saved witness, charge loads", queried,
          yy+aa+mark <= t, rY+rZ+hh+mark <= t)
    # These are consequences of three distinct block assignments on this row.
    witness = queried+[epsilon>0, 2*t<yy+aa+2*mark+hh+b+rZ, n+dp+nu>Q]
    witness += prove(name+" same witness, union excess", witness, Q<yy+S0+rV,
                     epsilon<limit-rV, limit-rV<top, top<=X+Y-7-2*w,
                     X+Y-7 <= r("11")/3, rV<limit, b<=k-xx,
                     rZ<=30+X0-Y0+lam, lam<=7-Y0+w, d<=90+Y0-X0-w-R0, d<97)
    qb,qe,qw = k-xx-b,k-xx-d,k-b-d
    mstar = f+(xx+epsilon)/2
    leave_be = xx+f-mstar
    leave_ew = (mstar+qb-qe)/2
    leave_bw = (mstar-qb+qe)/2
    witness += prove(name+" adaptive threshold", witness, xx+epsilon<60+2*X+Y,
                     60+2*X+Y<=76, xx-60-3*epsilon>28-3*X-2*Y,
                     28-3*X-2*Y>0, 60+2*epsilon<mstar, mstar<xx-epsilon,
                     threshold<mstar,mstar<68, qb==d-60+epsilon, qe==b-60+epsilon,
                     qb<41, qe<127-mstar, qb<mstar, qe<mstar, b+d>169)
    witness += prove(name+" amounts left in the three doubles", witness,
                     qb>=0,qe>=0,qw>=0,0<leave_be,leave_be<=xx,
                     0<leave_ew,leave_ew<=d,0<leave_bw,leave_bw<=b,
                     qb+qe+leave_be+leave_ew+leave_bw==union-t,
                     leave_ew+leave_bw==mstar)
    prove(name+" seven nominal bounds", witness,
          union-t-mstar+60<=3*t-union, 2*leave_be+qb+qe==Q,
          mstar+qb<Q,mstar+qe<Q,qb+qe+qw+120<2*Q,
          2*leave_be+2*leave_bw+3*qb+qe==2*(union-t)-mstar,
          2*leave_be+2*leave_ew+3*qe+qb==2*(union-t)-mstar,
          2*(union-t)-mstar<=2*Q)
    # unit is the normalized size of one point. The integers floor(EW), floor(BW)
    # cannot increase a trace; ceil(BE) can increase it by strictly less than unit.
    unit,be,ew,bw,pb,pe = Reals("unit be ew bw pb pe")
    rounded = witness+[unit>0,0<=be,be<leave_be+unit,0<=ew,ew<=leave_ew,
                        0<=bw,bw<=leave_bw,ew+bw<=60,0<=pb,pb<=qb,0<=pe,pe<=qe]
    s = be+ew+bw+pb+pe
    doubles = (be,ew,bw)
    privates = (0,pb,pe)
    contacts = (ew+bw,be+bw+pb,be+ew+pe)
    singles = [2*h0+sum(privates)-privates[i] for i,h0 in enumerate(doubles)]
    pairs = [s+contacts[i]-h0+qi for i,(h0,qi) in enumerate(zip(doubles,(qw,qb,qe)))]
    prove(name+" seven inequalities after rounding", rounded, s<=3*(t+unit)-union,
          *(s0<=Q+2*unit for s0 in singles), *(s0<=2*Q+4*unit for s0 in pairs))


def rounding():
    # Fractions are sorted in descending order. Their integral sum counts how
    # many leading entries are rounded up. Ties may use either order.
    fractions = list(Reals("frac0 frac1 frac2"))
    for parts in (2,3):
        fs = fractions[:parts]
        basic = [0<=fs[-1],fs[0]<1]+[a>=b for a,b in zip(fs,fs[1:])]
        for ups in range(parts):
            errors = [int(j<ups)-e for j,e in enumerate(fs)]
            subsets = [sum(sub) for n in range(1,parts+1) for sub in combinations(errors,n)]
            margin = [And(-1<e,e<1) for e in subsets]
            if parts==2:
                margin.extend(And(2*e>=-1,2*e<=1) for e in subsets)
            prove(f"Largest remainders: {parts} parts, {ups} round upward",
                  basic+[sum(fs)==ups], sum(errors)==0, *margin)
    first,second,third = Reals("error1 error2 error3")
    prove("Two partly queried regions", [0<=first,first<1,0<=second,second<1], first+second<2)
    prove("One extra point and one rounded amount", [first<1], 1+first<2)
    prove("Three split regions: two binary", [2*first<=1,2*second<=1,third<1],
          first+second+third<2)
    prove("Three binary splits", [2*first<=1,2*second<=1,2*third<=1],
          first+second+third<=r("1.5"))
    # All variables below are point counts. budget-1 is ceil(target), as
    # expressed exactly by budget-2 < target <= budget-1 and integer budget.
    budget, count, union_count, load, capacity = Ints("budget count union_count load capacity")
    target, wanted = Reals("target wanted")
    ceil_budget = [target>0,budget-2<target,target<=budget-1]
    prove("Query size and integer budget", ceil_budget+[count<target+2],
          count<=budget, integers=True)
    prove("Integral ceiling respects region capacity",
          [0<=wanted,wanted<=capacity,count-1<wanted,wanted<=count], 0<=count,count<=capacity,
          integers=True)
    prove("Integral floor respects region capacity",
          [0<=wanted,wanted<=capacity,count<=wanted,wanted<count+1], 0<=count,count<=capacity,
          integers=True)
    # max(d0*N+1,h*N) increases the nominal maximum by at most one;
    # strict h<x and d0<x allow it in X on the integer lattice.
    dn,hn,xn = Ints("dn hn xn")
    # When g changes sign only one of the first mark and the optional U cut
    # has a rounding error. The one extra point in X is paid separately.
    sign, = Reals("mark_parameter")
    prove("First query, one extra point with a signed mark",
          [0<=first,first<1,0<=second,second<1,
           Implies(sign<=0,first==0),Implies(sign>=0,second==0)],1+first+second<2)
    # A symmetric cut rounds each exclusive part upwards. If a desired cut
    # fits in an integral cell then its ceiling fits there as well.
    shared, region, needed, points = Reals("shared region needed points")
    prove("Symmetric cut, cost and new contacts",
          [0<=shared,shared<=target,2*needed==target-shared,needed<=points,points<needed+1],
          shared+2*points<target+2,region-points<=(2*region+shared-target)/2)
    prove("Integer selection in X for F", [0<=dn,dn<xn,0<=hn,hn<xn],
          larger(dn+1,hn)<=xn, larger(dn+1,hn)<=larger(dn,hn)+1,
          xn-larger(dn+1,hn)+dn<xn, integers=True)
    prove("Ceiling in BE, floors in EW and BW: query budget",
          [0<=first,first<1,0<=second,second<1,0<=third,third<1],
          -first+second+third<2)
    left, right = Reals("left right")
    left_ceil,right_ceil = Reals("left_ceil right_ceil")
    negative("Rounding both doubles touching W upwards spoils its cap",
             [left==r(".5"),right==r(".5"),left_ceil==1,right_ceil==1],
             left_ceil+right_ceil<=left+right,left_ceil+right_ceil,left+right)
    prove("Colour-cut margins in point counts", ceil_budget,
          3*budget-3*target>=3,2*budget-2*target>=2,4*budget-4*target>=4,integers=True)
    prove("Half splits force the minimum integer union",
          [union_count<2*budget-1, 2*load<=union_count+3], load<=budget,integers=True)


if __name__ == "__main__":
    print("P7 arithmetic audit at t/k = 157/187. z3-solver", version("z3-solver"))
    capacities()
    initial()
    minima()
    replies()
    facts = orientation(coordinates())
    concentrated = concentration(facts,*cross(facts))
    for reverse in (False,True):
        compact(concentrated, reverse)
    rounding()
    print(f"Verified {counts['implications']} implications and {counts['controls']} negative controls.")
