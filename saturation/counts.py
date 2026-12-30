"""Independent finite checks of support counts and polynomial identities."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from collections import Counter

def check(ok):
    if not ok:
        raise ValueError("identity failed")

active = set(range(4))
U, F = 4, 5
masks = []
for bits in product([0,1], repeat=6):
    x = {i for i,v in enumerate(bits) if v}
    if not x:
        continue
    deg = len(x & active)
    if (deg >= 3 and x - active) or (deg == 2 and {U,F} <= x):
        continue
    masks.append(x)
check(len(masks) == 42)
for i in active:
    A = active - {i}
    slots = A | {U,F}
    kinds = Counter()
    for x in masks:
        r = len(x & active)
        terms = [r == 4, r == 3 and i not in x, r == 2 and i not in x and U in x,
                 r == 2 and i not in x and F in x,
                 r == 1 and i not in x and {U,F} <= x]
        check(len(x & slots) <= 3 and sum(terms) == int(len(x & slots) == 3))
    for x,y in combinations_with_replacement(masks,2):
        if not slots <= x | y:
            continue
        if A <= x or A <= y:
            center, partner = (x,y) if A <= x else (y,x)
            check({U,F} <= partner and not center - active)
            kinds["center"] += 1
            continue
        if len(x & active) > len(y & active):
            x,y = y,x
        if len(x & active) == 1:
            check(len(x & A) == 1 and y & A == A-x)
            kinds["N" if i in y else "M"] += 1
        else:
            check(len(x & active) == len(y & active) == 2 and
                  {U,F} <= x | y and not (x & y) - active)
            kinds["double"] += 1
    check(kinds == dict(center=10,N=3,M=15,double=12))
print("42 masks, four omissions, 40 covering types each")

# Each identity has degree at most two in each variable. The grid suffices
# by univariate interpolation, applied successively in the variables.
grid = [Q(-1),Q(0),Q(1)]
for d,l in product(grid,repeat=2):
    r = d-l
    B = d+l+r/4
    gap = (3*d+l)**2/4 - (B+d)*(l+r/2) - 5*B*r/8
    check(32*gap == 11*d*d+10*d*l+11*l*l)
for r,h,x in product(grid, repeat=3):
    a,w,B = r/2-h,r/2,1+r/4
    z = h*(3-5*r/4+2*h+x)+h*w+B*(2*a+r/2-x)-r/4*(4*a-r/2-x)+a*(a+w)
    check(z == 3*r/2+r*r/2+h*(1-7*r/4)+3*h*h+(h-1)*x)
print("Both polynomial identities passed")
