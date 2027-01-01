"""Independent finite arithmetic and sharpness checks for the counting criteria."""
from itertools import product
from math import comb
from fractions import Fraction as Q

def check():
    count = triples = pairs = 0
    for m in range(129):
        assert m <= 2 + comb(m,3)
        assert m <= 1 + comb(m,2)
    assert comb(31,2)==465 and comb(32,3)==4960 and comb(13,2)==78
    assert 54 + 72 + Q(44640,15000) <= Q(3,4)*(298-126)
    assert 54 + Q(270,4) + Q(44640,6000) <= Q(3,4)*(298-126)
    assert 54 + 72 + Q(44640,14000) > Q(3,4)*(298-126)
    ratios = [(Q(n-7, 8*comb(n,2)), n) for n in range(8,101)]
    assert max(ratios)[0]==Q(1,104)
    assert [n for a,n in ratios if a==Q(1,104)]==[13,14]
    for k in list(range(1,901))+[5999,6000,6001,13999,14000,14999,15000,15001,120000]:
        start=(3*k+5)//4
        for T in sorted({t for t in (start,start+1,k,(5*k)//6) if start<=t<=k}):
            L=4*T-3*k
            j=L//4
            assert T-j==(3*k+3)//4
            assert j//497==L//1988 and (L//8)//497==L//3976
            assert k-(T-j)<=T-(k+1)//2<=T-(2*T-k)//2
            for z in range(T+1) if k<=900 else (0,T//2,T-1,T):
                ell=(27*k-5*T-1)//9-z
                w=k//4
                h=(2*T+2-z)//2-w
                assert 2*ell+comb(32,3)*(k//15000)<32*h
                assert 2*(ell-w)+comb(32,3)*(k//6000)<32*h
                count+=1
            w=k//8
            assert k-w+comb(13,2)*(k//104)<13*((2*T+2-k)//2-w)
            assert k-T-2*j>=Q(k-3*L,4)
            assert ((k-T-2*j)*4-(k-3*L)) in range(7)
            pairs+=1
    for mask in product((0,1), repeat=6):
        assert sum(mask)<=2+sum(mask[i]*mask[j]*mask[l] for i in range(6)
                    for j in range(i+1,6) for l in range(j+1,6))
        triples+=1
    print("Fixed/adaptive count bounds",count)
    print("Two-stage and board inequalities",pairs)
    print("Six-position masks",triples)
    print("Best tested denominator for the thirteen-row union method",104)
    print("All checks passed.")
if __name__=="__main__":
    check()
