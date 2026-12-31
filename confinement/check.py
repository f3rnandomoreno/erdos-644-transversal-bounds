"""Independent finite checks of rounding, slack and claim comparisons.

These integer tuples need not be realized by a hypergraph.
The proof of the set-theoretic implications is in the Lean modules.
"""
from collections import Counter


def require(test, *args):
    if not test:
        raise ArithmeticError(args)


def run():
    counts = Counter()
    for k in range(1, 1201):
        for t in range((3*k+5)//4, k+1):
            d = k-t
            lam = 4*t-3*k
            counts["parameters"] += 1
            base = 3*t+1-(k+1)//2
            q0 = (9*k-10*t-1)//2
            q14 = (123*k-137*t-9)//27
            q7 = (60*k-67*t-5)//13
            if 59*t+20 <= 51*k:
                require(q14 <= q0, "extension", k, t)
                require((83*t+8-15*k)//27 + 1 >= base, "volume", k, t)
            if 73*t+16 <= 58*k:
                require(q7 <= q0, "slope", k, t)
                require(5*t < 4*k, "domain", k, t)
                if q7 < q0:
                    counts["strict improvements over (9k-10T-1)//2"] += 1

            # Under the old strict bound h is positive. Only adverse
            # parameters up to the threshold of the stronger test matter.
            for rho in range(lam//2+1, (7*lam+4)//13+1):
                n = k+t+rho
                h = 2*rho-lam
                s = 2*t-k-rho
                ell = t+s-k
                q = 3*d-rho
                require(2*s+h == k and h > 0 and s+ell+h == t, "parameters", k,t,rho)
                first = 83*t+8 >= 27*n + 15*k
                second = 47*t+4 >= 16*n + 7*k
                require(first == (14*h <= rho+8), "extension I", k,t,rho)
                require(second == (8*h <= d+4), "extension II", k,t,rho)
                require(59*t+20 > 51*k or not first or second, "extension range", k,t,rho)
                if first and second:
                    counts["adverse extension tuples"] += 1
                    require(2*d+2 <= s < 2*t-k and 0 <= ell <= t, "outside", k,t,rho)
                    require(2*(ell+h) <= t+2 and s <= t, "shared", k,t,rho)
                    # Largest deficit, smallest contact, weakest lower bound.
                    e = 3*h-2
                    r = s-e
                    x2 = 2*r-rho
                    require(0 < rho-e and r >= 0 and r+s <= k, "blocks", k,t,rho)
                    require(t+(s-rho)+2*r >= 2*k, "first veto", k,t,rho)
                    require(4*d+2*e <= x2 and 4*d < x2, "lower", k,t,rho)
                    require(k+rho-e+r+2*e == 2*t, "upper", k,t,rho)

                if q < 1 or 5*t >= 4*k:
                    continue
                require((67*t+13*q+4 >= 60*k) == (7*h <= rho+4), "slope I", k,t,rho)
                require((15*t+4*q >= 14*k) == (t+2*rho <= 2*s), "slope II", k,t,rho)
                require(73*t+16 > 58*k or q <= q7 or 15*t+4*q >= 14*k, "range", k,t,rho)
                if t + 2*rho > 2*s:
                    continue
                counts["adverse exchange tuples"] += 1
                e = (5*h-5)//2
                j = t-(k+1)//2
                require(2*d+2 <= s < 2*t-k and s < q and 0 <= ell <= j, "cap", k,t,rho)
                require(k-t+j-2*rho >= ell and e >= 0, "second veto", k,t,rho)
                require(2*(n-(2*t+1+j)+2*(h-1))+5 <= 5*h, "deficit", k,t,rho)
                require(2*s-rho >= 4*d+2*e and 2*s-rho > 4*d, "exchange", k,t,rho)
                require(2*k <= t+(s-rho)+2*s and 3*t == n+s, "cost", k,t,rho)
    k,t = 13000,9880
    before, after = (9*k-10*t-1)//2, (60*k-67*t-5)//13
    require((before,after) == (9099,9079), "example")
    for item in sorted(counts):
        print(item, counts[item])
    print("Scalar illustration at (k,T) =", (k,t), "old", before, "new", after)


if __name__ == "__main__":
    run()
