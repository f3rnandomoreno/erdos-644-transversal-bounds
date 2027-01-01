"""Cross-check integer budgets, rounding, weighted loss and the three-list charge."""
from itertools import product, combinations_with_replacement

bounds = splits = losses = triples = 0
for k in range(1, 81):
    for T in range((3*k+3)//4, k+1):
        m = 4*T-3*k
        last = T-(k+1)//2
        assert 6*last-2*T == m-3*(k%2)
        assert k <= 2*(T-last)
        bounds += 1
        for z in range(m//2+1):
            # It suffices to inspect the largest b allowed at each a.
            for a in range(m-2*z+1):
                b=m-2*z-a
                n=2*T-k-z-a
                assert 0 <= n <= k
                assert k+n+z+a <= 2*T
                assert k+(k-n)+z+b <= 2*T
                splits += 1
        for s in range(m+1):
            for e in range(13):
                # delta = e/(12*k), so 6*k*delta = e/2.
                r=max(0, s-e//2)
                if 2*r+e < 2*(s+1):
                    assert 2*(r-1)+e < 2*s
D = 4
for n in (4,5):
    degrees = list(product(range(5), repeat=n))
    for seq in combinations_with_replacement(range(D+1), n):
        w = tuple(reversed(seq))
        excess = sum(w)-2*D
        if not (0 <= excess <= 2):
            continue
        masks = []
        for d in degrees:
            if sum(v*i for v,i in zip(w,d)) < 6*D:
                continue
            q = d.count(4)
            low = sum(v for v,i in zip(w,d) if i <= 2)
            quad = sum(v for v,i in zip(w,d) if i == 4)
            assert low <= quad+3*excess
            masks.append((d,q))
        for z in range(n):
            mu=w[z]
            if not mu:
                continue
            k=(D+mu-1)//mu
            surplus=sum(w[:z])-mu*z
            # Maximum weight lost when a tested subset is restricted to triples.
            for d,q in masks:
                low=sum(w[i] for i in range(z,n) if d[i]<=2)
                rest=sum(w[i] for i in range(z,n) if d[i]!=3)
                assert low <= surplus + mu*q + 3*excess
                assert rest <= surplus + 2*mu*q + 3*excess
                losses += 1
            for bits in product((False,True),repeat=n-z):
                U=[i for i in range(z,n) if bits[i-z] and w[i]>0]
                if sum(w[i] for i in U)+3*excess < 3*sum(w[:z]):
                    continue
                # Pareto pruning: for each triple subset keep only the lowest q.
                options={}
                for d,q in masks:
                    s=sum(1<<i for i in U if d[i]==3)
                    options[s]=min(options.get(s,n+1),q)
                for s in options:
                    assert 3*z*D <= (s.bit_count()+2*options[s])*D+6*k*excess
                for a,b,c in combinations_with_replacement(options,3):
                    cost=2*(options[a]+options[b]+options[c])
                    assert 3*z*D <= ((a&b&c).bit_count()+cost)*D+12*k*excess
                    triples+=1
print(f'budgets={bounds} splits={splits} losses={losses} triple_checks={triples}')
print('Exact arithmetic and finite loss checks OK')

