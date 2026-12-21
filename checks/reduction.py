"""Numerical audit of the P7 reduction at t = 21, up to the gap.

Run with Python 3 and z3-solver. No local modules or data files are read.
All sizes are in units of k/25 and all decimal literals are exact rationals.
Every implication is checked by refuting its negation over the reals. Each
set of premises must itself be satisfiable. The negative controls require
counterexamples to deliberately incorrect versions of some of the claims.
These are examples in a scalar relaxation, not examples of hypergraphs.

The combinatorial input (which replies exist, the incidences and the block
assignments) and the passage to integer counts are justified in the paper.
The final marking argument is separate.
"""
from z3 import And, If, Implies, Not, Or, RealVal, Reals, SolverFor, is_true, sat, unsat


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


def solve(label, assumptions):
    solver = SolverFor("QF_LRA")
    solver.add(*assumptions)
    result = solver.check()
    if result != sat:
        raise AssertionError((label, "premises", result))
    return solver


def prove(label, assumptions, *claims):
    if not claims:
        raise ValueError(label)
    solver = solve(label, assumptions)
    solver.add(Not(And(*claims)))
    result = solver.check()
    if result == sat:
        model = solver.model()
        raise AssertionError((label, model, [c for c in claims if not is_true(model.eval(c, model_completion=True))]))
    if result != unsat:
        raise AssertionError((label, result))
    print("PASS", label)
    return list(claims)


def negative(label, assumptions, false_claim, *measurements):
    solver = solve(label, [*assumptions, Not(false_claim)])
    model = solver.model()
    print("DETECTED", label, [model.eval(x) for x in measurements])


t = r("21")
f, H, Q, P = 25-t, 50-t, 2*t-25, 3*t-50
L, delta = P-f, 6*t-125
M, N = H-3*L, 4*f-L
threshold, cutoff, gap_end = Q/2, r("34")/3, r("9.4")
orient = 20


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
    rest = 25-q-s-a
    basic = [0 <= p, 0 <= q, 0 <= s, 0 <= h, h <= p,
             0 <= a, 0 <= b, 0 <= d, rest >= 0]
    row1 = [q+h+b,s+h+d,p+a]
    row2 = [q+s+h+d,p+a,q]
    row3 = [s+h+d,p+a,q+b]
    prove("Load identities for rows I, II and III", basic,
          sum(row1)+rest == 25+p+2*h+b+d,
          row2[0]+row2[1]+rest == 25+p+h+d,
          row2[0]+row2[2]+b == 2*q+s+h+d+b,
          sum(row2)+rest+b == 25+q+p+h+d+b,
          row3[0]+row3[1]+q+rest == 25+p+h+d)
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
    privates = [25-sig+v for v in sizes]
    profile = [v >= 0 for v in sizes + privates]
    prove("Cyclic assignment", profile + [sig >= 75-2*t],
          (sig+sum(privates))/2 == (75-sig)/2, (75-sig)/2 <= t)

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
                 sig+privates[1] == 25+q)
    traces = [0 <= h, h <= p, 0 <= a, a <= privates[0], 0 <= b, b <= privates[1],
              0 <= d, d <= privates[2], a+b+d+h <= 25]
    small = low + traces + [p <= f, h == 0]
    loads = [p+a, q+b, s+d]
    prove("Three small products", small, sig < t,
          *(sum(loads)-v <= 2*p+25 for v in loads), 2*p+25 < 2*t,
          *(sum(loads)+v+u <= 3*p+50 for u, v in zip(sizes, loads)), 3*p+50 < 4*t)
    # sigma<t gives b<=f+q by the cut. For sigma>=t this follows from b<=25-p-s.
    unordered = low + traces + [p > f, h <= pos(sig-t), Implies(sig < t, b <= f+q)]
    negative("Dropping the order before the query", unordered,
             h+s+d <= t, p, q, s, h+s+d)
    queried = unordered + [q >= s]
    queried += prove("First two loads", queried,
                     b <= f+q, h+q+b <= t, h+s+d <= t)
    prove("Row I", queried + [h > 0, p+a <= t],
          25+p+2*h+b+d <= 75-sig+2*h,
          75-sig+2*h <= 75+sig-2*t, 75+sig-2*t < 3*t)
    over = queried + [p+a > t]
    ell = p+a-t
    extra = 25-q-s-a
    l1, l2, l3 = h+q+b+ell, h+s+d+ell, p+a-ell
    prove("Overflow, joint capacities", over,
          0 <= ell, ell <= a, l3 == t, l1+l2+p-h == sig+h+b+d+2*ell,
          sig+h+b+d+2*ell <= 3*p+2*f, 3*p+2*f <= 2*t,
          l1+l2+l3+p-h+extra == 25+2*p+h+b+d+ell,
          25+2*p+h+b+d+ell <= 3*p+H, 3*p+H <= 3*t)
    # Discard the asymmetric cut b<=f+q when interchanging the sides.
    failed = low + traces + [p+a > t, h+q+b <= t, h+q+b+ell > t]
    prove("Overflow, individual failure on either side", failed,
          d < p+q-Q, p+s+d < p+sig-Q, p+sig-Q <= larger(p+f, 3*p+f-Q),
          larger(p+f, 3*p+f-Q) <= t, 2*p+s+d+a <= 25+2*p-q+d,
          25+2*p-q+d < 3*p+2*f, 3*p+2*f <= 2*t, 25+2*p+h+b+d < 3*t)
    negative("Increasing the maximum from 34/3 to 11.34",
             [p == r("11.34")], 3*p+2*f <= 2*t, 3*p+2*f, 2*t)


def minima():
    x, y, z, m, a, b, d, h = Reals("x y z m a b d h")
    # The equal cut in a pair of size m gives new contacts a and b.
    cut = [2*f < m, m <= gap_end, a >= 0, b >= 0, 2*a <= H-m, 2*b <= H-m]
    cut += prove("Equal cut", cut,
                 0 <= (t-m)/2, (t-m)/2 <= 25-m,
                 m+a+b <= H, m < r("10.5"), a < r("10.5"), b < r("10.5"))
    prove("Existence of a restricted profile", cut + [middle(m, a, b), star(m, a, b)],
          Or(a <= m, b <= m))
    profile = [x >= y, y >= z, z >= 0, x+y <= 25]
    prove("Unrestricted improvement", profile + [2*x+y > H],
          x > 0, y <= 25-x, 50-2*x-y < t)
    prove("Other smaller pair", profile + [2*x+y <= H, 0 <= m, m < x, 2*x+m > H],
          m < t, 50-2*x-m < t)
    restricted = profile + [x <= r("10.5"), y <= m, m <= gap_end, middle(x, y, z)]
    restricted += prove("Restricted middle contact", restricted, y > threshold)
    prove("Restricted improvement", restricted + [2*x+y > H, a >= 0, b >= 0,
          2*a <= H-y, 2*b <= H-y, star(y, a, b)],
          (t-y)/2 <= 25-y, a < x, b < x, Or(a <= m, b <= m))

    bounded = profile + [2*x+y <= H]
    big = bounded + [x >= cutoff]
    big += prove("Large maximum", big, y <= r("19")/3, x-y > f,
                 x-z > f, x < t)
    margin = H-2*x
    cap = smaller(margin, x-P)
    line = 5*x+2*f+2*margin+2*cap
    peak = (H+P)/3
    huge = big + [x >= P+y]
    prove("Largest maximum, query and capacities", huge,
          margin <= 3, y <= cap, z <= cap, x+y+z < t,
          t-x-y-z <= 25-y-z, 25-y-z-(t-x-y-z) == x+f, 25-x < x,
          2*margin < t, 2*x+f+2*margin < 2*t,
          line <= 5*peak+2*f+4*(peak-P), 5*peak+2*f+4*(peak-P) < 4*t)
    prove("Largest maximum, separate products", huge + [a <= x+f, b <= margin, d <= margin],
          x+a+larger(y+b, z+d) <= 2*x+f+2*margin, 2*(x+a)+y+b+z+d+x <= line)
    rest = big + [x < P+y]
    prove("Remaining large maximum, query", rest, 25-x+z < t, t <= 50-x-y,
          25-y-z-(t-(25-x+z)) == H-x-y)
    prove("Remaining large maximum, loads", rest + [x <= a, a <= H-x-y,
          h+b <= 25-a, Implies(h+b < x, 2*x+h+b <= H)],
          h+y+b <= 25-x+y, 25-x+y < t, 2*x+a <= H+x-y,
          H+x-y < 2*t, 25+2*x+h+b <= 3*t)
    bounded += prove("Minimum after excluding large maxima", bounded + [x < cutoff, middle(x,y,z)],
                     y > threshold, x <= Q)
    prove("Small third contact", bounded + [star(x,y,z)],
          z < x+y-P, x+y <= 2*H/3, x < r("10.25"))
    negative("Making the profile bound strict",
             bounded + [star(x,y,z)], 2*x+y < H, x, y, z)


def replies():
    x, y, z, h, c, a = Reals("x y z h c a")
    d0, u, v = 25-x-y, 25-y-z, 25-x-z
    g, gp = f+z-x, f+z-y
    base = [x >= y, y > threshold, 2*x+y <= H, z >= 0, z < x+y-P]
    # The first mark and an optional cut in U precede the extra point.
    prove("First query", base,
          x < r("10.25"), x+y <= 2*H/3, 0 <= d0, 0 <= u, 0 <= v,
          pos(g) <= z, pos(-g) <= u, y+d0+z-pos(g)+pos(-g) == t,
          u+pos(g)-pos(-g) == H-x-y)
    first = base + [0 <= h, h < x, 0 <= c, c <= H-x-y]
    first += prove("First contact bounds", first, h <= Q, c <= Q, y+h+c <= H)
    first.append(star(y, h, c))
    prove("First reply stays in the restriction", first,
          Or(h <= threshold, c <= threshold))
    first.append(c >= x)  # Minimality.
    first += prove("First reply", first, h < y+c-P, y+c-P <= 4*f-x)
    nonpositive = first + [g <= 0, 0 <= a, a <= v, h+c+a <= 25]
    prove("Nonpositive g, row II", nonpositive + [y+z+h <= t],
          x+c <= H-y, H-y < t, y < t, 25+x+h <= 25+4*f, 25+4*f < 2*t,
          2*y+z+h+a <= 2*y+z+25-x, 2*y+z+25-x <= 25+y+z, y+z < H-P,
          25+y+z < 2*t, 25+x+y+h+a <= 50+y, 50+y < 3*t)
    prove("Nonpositive g, row III", nonpositive + [y+z+h > t],
          z > t-4*f+x-y, y+a < orient, z+h <= 4*f, x+c < t, 25+x+h < 2*t)

    base += [g > 0]  # The two preceding assignments exclude g<=0.
    base += prove("Two ordered marks", base,
                  L < y, x < 10, z > x-f, z > 5,
                  x+y-P <= r("19")/3, g <= gp, gp < 1, gp <= z)
    a1, b1 = Reals("a1 b1")
    for label, i, l in [("G", x, y), ("I", y, x)]:
        mark = f+z-i
        query = base + [0 <= h, h < i, i <= c, c <= H-l-i]
        prove(label+" query and first reply", query + [star(l,h,c)],
              l+d0+z-mark == t, 25-l-z+mark == H-i-l,
              h+l+c <= H, c <= Q, h < l+c-P, l+c-P <= 4*f-i)
        trial = query + [l+z+h <= orient, 0 <= a1, a1 <= 25-l-z,
                         0 <= b1, b1 <= f+z]
        trial += prove(label+" orientation query", trial,
                       l+z+h < t, 25+z >= t, 25-(t-z) == f+z,
                       l < cutoff, a1 < cutoff, b1 < cutoff, l+a1+b1 <= H)
        trial += [middle(l,a1,b1), star(l,a1,b1)]
        trial += prove(label+" orientation dichotomy", trial, (a1 > threshold) != (b1 > threshold))
        prove(label+" orientation, row III", trial + [a1 > threshold],
              b1 < l+a1-P, l+a1-P <= 3*f-z, z+b1 <= 3*f, i+a1 <= 25+f-l,
              z+b1 < t, i+a1 < t, l+25-i-z < 21, 25+i+b1 <= 25+4*f)
        prove(label+" orientation, row II", trial + [b1 > threshold],
              a1 < l+b1-P, l+b1-P <= l+z-L, l+h+a1 <= l+orient-L,
              l+orient-L < 21, c+b1 <= H-l-i+f+z,
              H-l-i+f+z < 20, c+a1 <= H-i+z-L,
              H-i+z-L < 17, 25+c+a1 < 2*t,
              2*l+h+25-b1 < l+orient-z+25-threshold,
              l+orient-z+25-threshold < 2*t,
              50+l+c-b1 <= 50+H-i-b1, 50+H-i-b1 < 3*t)


# The same variables are used throughout the reduction. X,Y are offsets,
# and C,Cp stand for the excesses of the two first contacts (C_* and C_*').
X, Y, w = Reals("X Y w")
x, y, z = L+X, L+Y, 2*L-P+X+Y-w
d0, u, v = 25-x-y, 25-y-z, 25-x-z
g, gp = f+z-x, f+z-y
J, Jp = M-2*X-Y, M-X-2*Y
C, Cp, D, Dp, R, S = Reals("C Cp D Dp R S")
h, c, a = N-X-D, x+C, L+D-R
hp, cp, ap = N-Y-Dp, y+Cp, L+Dp-S
ell = pos(Y-D)
p, q, i, j, o = Reals("p q i j o")
eta = p-x
T, Tp = delta-4*X+2*Y+2*w, delta-4*Y+2*X+2*w
K = pos(X-2*Y)


def coordinates():
    original = [x >= y, y > threshold, 2*x+y <= H, z >= 0, z < x+y-P, g > 0]
    prove("Offset identities and ranges", original,
          0 < w, w < Y, Y <= X, 2*X+Y <= 2,
          X < 1, Y <= r("2")/3, z == 5+X+Y-w,
          g == Y-w, gp == X-w, v == L+J+w, u == L+Jp+w)
    # We keep w>0 and allow equality in w<=Y to check a wider system.
    base = [0 < w, w <= Y, Y <= X, 2*X+Y <= M]
    for label, X1, Y1, C1, D1, R1, J1, V, h1, c1, a1 in [
            ("G", X, Y, C, D, R, J, v, h, c, a),
            ("I", Y, X, Cp, Dp, S, Jp, u, hp, cp, ap)]:
        facts = [h1 >= 0, L+X1 <= c1, c1 <= H-x-y, h1 <= L+Y1+c1-P,
                 h1+c1+a1 <= 25, 0 <= a1, a1 <= V, L+Y1+z+h1 > orient]
        converted = prove(label+" coordinates", base+facts,
                          0 <= C1, C1 <= J1, D1 >= 0, D1+C1 >= J1, R1 >= C1,
                          D1 <= J1+w+R1, D1 < delta+2*Y1-w, 25-h1-c1-a1 == R1-C1)
        base += converted
    prove("Second query", base, d0 >= 0, d0 < x, h >= 0, h < x,
          ell == pos(h-d0), 2*g+ell <= 3*Y, 3*Y < z, z-g-ell <= z,
          y+larger(d0,h)+z-g-ell == t)
    cut = base + [p >= 0, 0 <= q, q < x, 0 <= j, j <= g+ell, p <= u+j]
    cut += prove("Second reply, upper estimates", cut, u+j <= H-x-y+ell,
                 p <= Q, q <= Q, y+p+q <= H+ell, H+ell < 3*Q-t)
    cut += [star(y,p,q)]
    prove("Second reply stays in the restriction", cut, Or(p <= threshold, q <= threshold))
    cut += [p >= x]  # Minimality.
    cut += prove("Second reply, two large contacts", cut, q < y+p-P)
    cut += [0 <= i, i <= q, 0 <= o, o <= v, p+q+o <= 25]
    base += prove("Second reply coordinates", cut,
                  0 <= eta, eta <= J+ell, q <= N-X+ell,
                  o <= 11-2*X-Y+w, q+o <= 25-x-eta,
                  0 <= i, i <= q, 0 <= j, j <= g+ell, o >= 0)
    prove("Second reply, initial loads", base,
          x+u+g+j == H-y+j, H-y+j <= H-L+Y, H-L+Y < t,
          y+v+g == H+y-2*x, H+y-2*x < t,
          z+d0+i <= 3*f+q, 3*f+q < t, x+u+j < t)
    # The two covers force each displayed strict failure of capacity.
    rhs1 = x+y+u+2*g+j+q-i+smaller(a,o)
    rhs2 = y+i+j+o
    base += prove("Two-block inequality", base+[2*t < rhs1],
                  q+smaller(a,o) >= P-2*Y+2*w-ell+i)
    base += prove("Three-block inequality", base+[t < rhs2],
                  i+o >= 3*f-2*Y+w-ell)
    base += prove("Combined inequality", base,
                  q+smaller(a,o)+o >= 25-4*Y+3*w-2*ell,
                  q+smaller(a,o) >= P+delta+2*X-3*Y+2*w-2*ell)
    base += prove("Consequences of the second reply", base,
                  5*X <= 4+2*Y-w+3*ell, 5*(X-Y) <= 4,
                  2*o >= 2*L+X-4*Y+3*w-3*ell, 2*o >= 2*L-6*Y, o >= 7)
    negative("Changing 2Y to Y in the upper bound for 5X", base,
             5*X <= 4+Y-w+3*ell, X, Y, w, ell)
    return base


def pivot():
    # m,n are the B,E contacts of the target. OW and NW have sizes d and nu.
    m, n, xx, d, nu = Reals("m n xx d nu")
    good = [0 <= xx, 0 <= m, m+xx <= 25, 0 <= n, n+xx <= 25,
            0 <= d, d+m+n <= 25, 0 <= nu, nu <= n, 25+n <= t+xx+m, m+d+nu <= t,
            25+n+d+nu <= 2*t, 25+2*m+2*d <= 2*t]
    # Give this much of the double to 2 and the rest to 13.
    piece = smaller(xx, t-m-d-nu)
    l1 = n+25-xx-m+xx-piece
    l2 = m+d+nu+piece
    l3 = m+d+xx-piece
    prove("Pivot, feasible split", good,
          0 <= piece, piece <= xx, l1 <= t, l2 <= t, l3 <= t,
          0 <= 25-xx-nu, l2+l3+25-xx-nu == 25+2*m+2*d, l2+l3+25-xx-nu <= 2*t)
    negative("Deleting the pivot joint capacity for blocks 2 and 3", good[:-1],
             l2+l3+25-xx-nu <= 2*t, m, d, l2+l3+25-xx-nu)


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
        bound = yy+aa+2*gg+hh+75-xx-4*t
        outer = 25-m-n-e
        remainder = pos(outer-lam)
        prove(name+" cross query", base,
              lam == delta-A+w-extra, lam > 0, gg+zz <= amount, amount <= z, t-xx-U < z,
              outer >= 0, xx+U+amount+smaller(lam,outer) <= t,
              outer-smaller(lam,outer) == remainder,
              yy+z-amount == f+xx+lam, f+xx+lam+hh+gg <= t,
              yy+V+gg < t, aa <= V, bound == N+3*A-2*B-2*w-loss,
              m <= N, V <= 25-2*L+f, m < threshold, m+V < t,
              xx <= r("12.5"), m+xx <= 25, n+xx <= 25, f+V < 25-threshold)
        reply = [0 <= YW, YW <= yy, 0 <= ZW, ZW <= z-amount,
                 YW <= BW, BW <= YW+d0, 0 <= VW, VW <= V]
        prove(name+" charge, loads", base+reply,
              YW+ZW+hh+gg <= t, yy+aa+gg <= t)
        reply += [2*t <= yy+aa+2*gg+hh+BW+ZW, xx+BW+ZW+VW <= 75-2*t]
        prove(name+" charge, consequence", base+reply, VW <= bound)
        # One of the four capacity tests must fail. Relax its strict failure
        # and replace the two unknown contacts by their upper bounds.
        nu_cap = smaller(V, bound)
        failure = Or(25+n >= t+xx+m, m+remainder+nu_cap >= t,
                     25+n+remainder+nu_cap >= 2*t, 25+2*m+2*remainder >= 2*t)
        simple = [n-m >= xx-f, n+bound >= Q, m+e <= 2*f+bound-lam,
                  n+e <= 25-threshold-lam]
        prove(name+" pivot failure", base+[failure], Or(*simple),
              Implies(remainder == 0, Or(simple[0],simple[1])),
              Implies(remainder > 0, Or(simple[0],simple[2],simple[3])))
        cases = [n-m >= 5+B, n-L-A >= loss+slope,
                 m+e <= 14+4*A-2*B-3*w-loss+extra,
                 n+e <= r("15.5")+A-w+extra]
        prove(name+" four alternatives", base, *(left == right for left,right in zip(simple,cases)))
        alternatives[name] = cases
    return alternatives["G"], alternatives["I"], alternatives["F"]


def concentration(base, G, I, F):
    for name, cases, A, D1, C1, R1, S1, slope, extra, cap in [
            ("G", G, X, D, C, R, S, T, 0, J), ("I", I, Y, Dp, Cp, S, R, Tp, K, Jp)]:
        prove(name+" branch 1 excluded", base, Not(cases[0]))
        prove(name+" branch 2", base+[cases[1]], C1 >= S1+slope, R1 >= S1+slope)
        prove(name+" branch 3", base+[cases[2]],
              R1 >= S1+slope+delta-A+w-extra, delta-A+w-extra > 0)
        prove(name+" branch 4", base+[cases[3]],
              R1 >= r("2.5")+D1+C1+w-extra, R1 >= r("2.5")+cap-extra+w,
              R1 >= r("2.5"))
    prove("Fourth branch thresholds", base, Jp >= X-Y, X-Y >= K, Tp >= 1-2*Y, 1-2*Y >= -r("1")/3)
    prove("F branch 4 excluded", base, Not(F[3]))
    prove("F branch 1", base+[F[0]], q <= 6-X-2*Y+ell,
          R <= 1+D-3*X+Y-2*w+3*ell,
          Implies(ell == 0, And(R <= 2-3*X+3*Y-3*w, R-T <= 1+X+Y, R <= 2)),
          Implies(ell > 0, And(R-T <= X+2*Y, R <= 1+Y)),
          Implies(ell > 0, R <= 1-3*X+4*Y-2*w), R < r("2.5"), R-T <= r("7")/3)
    prove("F branch 1 and G", base+[F[0], Or(*G)], S <= r("7")/3, Not(G[3]), Not(I[3]))
    f2 = base+[F[1]]
    prove("F branch 2", f2, S <= 1+2*X-2*Y-2*w,
          X-Y <= r(".8"), X <= r("14")/15, 3*X+K <= 2*X+r("1.6"),
          2*X+r("1.6") < r("3.5"), Not(I[3]))
    prove("F branch 2 and I", f2+[Or(*I)], R <= 2*Y-4*w, Not(G[3]))
    f3 = base+[F[2]]
    prove("F branch 3", f3, S <= 2*X+Y-5*w+2*ell,
          a >= 11-4*X-2*Y+6*w-2*ell+S)
    prove("F branch 3, zero ell", f3+[ell == 0], S <= 2, Not(I[3]))
    prove("F branch 3, zero ell and I", f3+[ell == 0, Or(*I)],
          R <= 2-Tp, 2-Tp <= r("7")/3, Not(G[3]))
    prove("F branch 3, positive ell", f3+[ell > 0],
          R+S <= -2+4*X+4*Y-6*w, R+S <= r("10")/3, -3+8*X+2*Y-8*w < 5)
    prove("F branch 3, upper bounds on S", f3+[ell > 0],
          Implies(S >= r("2.5"), R < r("2.5")),
          Implies(R >= S+T, 2*S <= -3+8*X+2*Y-8*w))
    prove("F branch 3, positive ell and G", f3+[ell > 0, Or(*G)],
          S < r("2.5"), Not(I[3]))
    prove("F branch 3, positive ell and both tests", f3+[ell > 0, Or(*G), Or(*I)],
          2*R <= r("11")/3, R < r("2.5"), Not(G[3]))
    all_tests = base+[Or(*G), Or(*F), Or(*I)]
    prove("Remaining branches", all_tests, Not(G[3]), Not(I[3]), Or(G[1],G[2]), Or(I[1],I[2]))
    # Only the implications used in the hand argument are retained here.
    g2, g3 = C >= S+T, R >= S+T+1-X+w
    i2, i3 = Cp >= R+Tp, S >= R+Tp+1-Y+w-K
    coarse = [0 < w, w <= Y, Y <= X, J >= 0, 0 <= C, C <= J, 0 <= Cp, Cp <= Jp,
              C <= R, Cp <= S, Or(g2,g3), Or(i2,i3)]
    prove("Input to concentration", all_tests, *coarse)
    coarse += prove("Joint concentration", coarse, X+Y >= 1+2*w)
    prove("I branch 2, concentration", coarse+[i2],
          3*X-2*Y <= 1-2*w, 5*Y >= 2+8*w, Y > r(".4"))
    prove("I branch 3, concentration", coarse+[i3],
          2*(X+Y) >= 3+5*w-Y-K, 3*X+Y < 3, X <= 2*Y, 2*X+3*Y >= 3+5*w, Y > r(".5"))
    prove("G and I cannot both use 3", coarse, Not(And(g3,i3)))
    prove("G branch 3, concentration", coarse+[g3],
          i2, R <= Jp-Tp, S <= -1+2*X-5*w, S < r(".6"))
    prove("G branch 2, concentration", coarse+[g2],
          S <= 1+2*X-3*Y-2*w, S <= r("1.4"))
    prove("Gap and offsets", coarse,
          X+Y >= 1+2*w, Y > r(".4"), X < r(".8"), K == 0, y > gap_end, S <= r("1.4"))
    negative("Replacing w>0 by w>=0 at concentration", [w == 0, X == r(".6"), Y == r(".4")]+coarse[1:],
             y > gap_end, X,Y,w)
    negative("Removing the I test before the gap", base+[Or(*G), Or(*F)], y > gap_end, x,y,z)


if __name__ == "__main__":
    capacities()
    initial()
    minima()
    replies()
    facts = coordinates()
    concentration(facts, *cross(facts))
    print("All reduction checks passed.")
