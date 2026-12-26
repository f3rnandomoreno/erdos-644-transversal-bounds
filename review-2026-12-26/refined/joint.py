"""Supplement to refined.tex, Lemma 11. Run python -I -B joint.py with Z3.

Check both rows before choosing either. The input is a scalar relaxation.
It assumes that each row has a real reply with the stated trace bounds,
the strict cyclic and charge inequalities, and a failed pivot. It also
assumes the exclusions of alternatives 1 and 4 for both first replies.
It does not construct an edge or establish any of these hypotheses.
"""
from z3 import And, If, Not, Or, Reals, RealVal, SolverFor, sat, unsat

X, Y, w, R, S = Reals("X Y w R S")
T = 7 - 4*X + 2*Y + 2*w
Tp = 7 - 4*Y + 2*X + 2*w
K = If(X > 2*Y, X - 2*Y, 0)
common = [0 < w, w < Y, Y <= X, 2*X + Y <= 16, X < 7, R >= 0, S >= 0]


def check(name, assumptions, result, *, control=False):
    solver = SolverFor("QF_LRA")
    solver.add(*assumptions)
    if solver.check() != sat:
        raise AssertionError((name, "premises"))
    solver.add(Not(result))
    expected = sat if control else unsat
    if solver.check() != expected:
        raise AssertionError(name)
    print("DETECTED" if control else "PASS", name)


def row(tag, X0, Y0, own, other, correction, slope):
    x, y = 67 + X0, 67 + Y0
    g = Y0 - w
    lam = 7 - g - correction
    # m,n,e refer to the target, the second edge in the ordered pair.
    # b,rZ,v,dp,nu are quantities of this row's single witness W.
    m, c, e, b, rZ, v, dp, nu = Reals(
        " ".join(tag + "_" + t for t in "m c e b rZ v dp nu".split()))
    n = y + c
    h_plus_a = 120 - X0 - own
    charge = 53 + 3*Y0 - 2*X0 - 2*w - own
    top = other - own - slope
    d = rZ + v
    eps = 247 - x - b - d
    exterior = 187 - m - n - e
    given = [
        0 <= m, m <= 53, 0 <= c, c <= other, e >= 0, exterior == other - c,
        n - m < x - 30, n + e > RealVal("123.5") - lam,
        0 <= dp, dp <= If(exterior > lam, exterior - lam, 0),
        0 <= nu, nu <= 83, 0 <= v, v <= 83,
        0 <= b, b <= 187 - x, 0 <= rZ, rZ <= 30 + X0 - Y0 + lam,
        eps > 0, 314 < y + h_plus_a + 2*g + b + rZ,
        Or(n + 187 - x - m > 157, m + dp + nu > 157,
           187 + n + dp + nu > 314, 187 + 2*m + 2*dp > 314),
    ]
    # The pivot contact nu comes from the same private trace as v.
    same_witness = nu <= v
    result = And(n + dp + nu > 127, 0 < eps, eps < charge - v,
                 charge - v < top, d < 97)
    check(tag + " before selection", common + given + [same_witness], result)
    check(tag + " dropping the common trace bound", common + given,
          eps < top, control=True)
    return given + [same_witness], eps, top


def main():
    gi, eps, upper = row("GI", X, Y, R, S, K, Tp)
    ig, eps2, upper2 = row("IG", Y, X, S, R, 0, T)
    both = common + gi + ig
    avg = X + Y - 7 - 2*w
    for name, a, b, excess in [("GI", upper, upper2, eps),
                               ("IG", upper2, upper, eps2)]:
        check(name + " chosen", both + [a < b],
              And(0 < excess, excess < avg, 3*avg <= 11))
    check("tie", both + [upper == upper2],
          And(eps < avg, eps2 < avg, 3*avg <= 11))


if __name__ == "__main__":
    main()
