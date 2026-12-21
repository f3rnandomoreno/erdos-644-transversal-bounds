"""Exact real-linear tests for the nested sets, small union and gap query.

The gap (8, 9.4] and the combinatorial implications are proved in seven.tex.
All sizes are in units of k/25. No floating point numbers are used.
"""
from z3 import And, Not, RealVal, Reals, SolverFor, sat, unsat


def verify(name, hypotheses, *claims):
    test = SolverFor("QF_LRA")
    test.add(*hypotheses)
    if test.check() != sat:
        raise AssertionError(("inconsistent premises", name))
    test.add(Not(And(*claims)))
    status = test.check()
    if status != unsat:
        raise AssertionError((name, status, test.model() if status == sat else None))
    print("PASS", name)
    return list(claims)


def detect(name, hypotheses, wrong):
    test = SolverFor("QF_LRA")
    test.add(*hypotheses, Not(wrong))
    if test.check() != sat:
        raise AssertionError(("undetected change", name))
    print("Detected", name)


def main():
    q = RealVal
    X, Y, w, C, D, R, Cp, Dp, S = Reals("X Y w C D R Cp Dp S")
    J, Jp = 2-2*X-Y, 2-X-2*Y
    T, Tp = 1-4*X+2*Y+2*w, 1-4*Y+2*X+2*w
    base = [0 < w, w < Y, Y <= X, J >= 0, Y > q("0.4"), X < q("0.8"),
            X+Y >= 1+2*w, 0 <= C, C <= J, 0 <= Cp, Cp <= Jp,
            D >= 0, Dp >= 0, C+D >= J, Cp+Dp >= Jp,
            R >= C, S >= Cp, D <= J+w+R, Dp <= Jp+w+S,
            R >= S+T, S >= R+Tp, S <= q("1.4"),
            D < 1+2*Y-w, Dp < 1+2*X-w]
    x, y, z = 9+X, 9+Y, 5+X+Y-w
    c, cp, h, hp, a, ap = x+C, y+Cp, 7-X-D, 7-Y-Dp, 9+D-R, 9+Dp-S
    g, gp = Y-w, X-w
    U, V = 25-y-z, 25-x-z
    outside = S-Cp
    take = 21-x-U-gp
    base += verify("nested sets and pivot", base, 0 < g, g <= gp, gp < z,
                   take == 2*y-x-8, 0 < take, take < y, 25+cp <= 21+x+hp,
                   25-hp-cp-ap == outside, 25-h-c-a == R-C,
                   x >= q("9.5"), x < q("9.8"))
    r, e, private, v = Reals("r e private v")
    b, d = r+private, e+v
    base += [0 <= r, r <= y-take, 0 <= e, e <= z-gp, 0 <= private, private <= 25-x-y,
             0 <= v, v <= V]
    base += verify("charge and pivot load tests", base, y+a+g <= 21, r+e <= 4+x,
                   r+e+h+g <= 21, b <= q("14.2"), hp+outside <= 8,
                   hp+outside+v <= 21, 2*(hp+outside) <= 17)
    K = 75-x-b-d
    spare = K-42
    cap = 7+3*Y-2*X-2*w-R
    base += [spare > 0, 42 < y+a+2*g+h+b+e, cp+outside+v > 17]
    base += verify("small union", base, v <= cap, spare <= cap-v, cap-v <= S-R-Tp,
                   S-R-Tp <= -T-Tp, -T-Tp <= q("2/3"), d <= q("40/3"))

    qb, qe, qw = 25-x-b, 25-x-d, 25-b-d
    m = q("9.4")
    u, left, right = x+4-m, (m+qb-qe)/2, (m-qb+qe)/2
    base += verify("allowed portions", base, qb == d-8+spare, qe == b-8+spare,
                   0 <= qb, 0 <= qe, 0 <= qw, qb < 7, qe < 7,
                   b > q("8.3"), d > q("8.3"), 0 < u, u < x, 0 < left, left < d,
                   0 < right, right < b, qb+qe+u+left+right == K-21,
                   m >= 2*spare+8, 2*u+qb+qe <= 17, m+qb <= 17, m+qe <= 17,
                   qb+qe+qw+16 <= 34, 2*(K-21)-m <= 34)
    # rho = 1/N. M/N >= 21+rho, and the contact on BE can rise by < rho.
    rho, be, bw, ew, pa, pb = Reals("rho be bw ew pa pb")
    t = 21+rho
    base += [rho > 0, 0 <= be, be < u+rho, 0 <= bw, bw <= right,
             0 <= ew, ew <= left, 0 <= pa, pa <= qb, 0 <= pb, pb <= qe]
    s = be+bw+ew+pa+pb
    # Opposite doubles, private traces, and full edge contacts in order W,B,E.
    doubles = (be, ew, bw)
    priv = (0, pa, pb)
    sizes = (qw, qb, qe)
    contacts = (bw+ew, be+bw+pa, be+ew+pb)
    second = [2*h + sum(priv) - priv[i] for i, h in enumerate(doubles)]
    third = [s + contacts[i] - h + sizes[i] for i, h in enumerate(doubles)]
    verify("expanded left sides", base,
           second[0] == 2*be+pa+pb, second[1] == 2*ew+pb, second[2] == 2*bw+pa,
           third[0] == 2*(bw+ew)+pa+pb+qw, third[1] == 2*be+2*bw+2*pa+pb+qb,
           third[2] == 2*be+2*ew+2*pb+pa+qe)
    cuts = [s <= 3*t-K] + [v <= 2*t-25 for v in second] + [v <= 4*t-50 for v in third]
    detect("missing private part in B", base, third[1] == s+be+bw-ew+qb)
    detect("missing private part in E", base, third[2] == s+be+ew-bw+qe)
    verify("seven cuts with rounding", base + [bw+ew <= 8], *cuts)
    detect("omitted gap", base, And(*cuts))
    detect("omitted rounding allowance", base + [bw+ew <= 8], 2*be+pa+pb <= 17)


if __name__ == "__main__":
    main()
