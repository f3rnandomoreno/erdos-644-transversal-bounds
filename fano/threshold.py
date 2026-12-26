"""Verificación exacta de las bases y los argumentos finitos del dictamen."""
from itertools import combinations as choose
from collections import Counter

ROWS = '1234567'
MASKS = ('145','246','347','167','257','356','1234','1235','1236','456')
BASES = ('1011100011','1102201001','2112200011','2203301001','1122211111','1132200222')
LIFT = '1112222000'

def expand(code):
    assert len(code) == len(MASKS)
    return [s for s,c in zip(MASKS,code) for _ in range(int(c))]

def loads(masks):
    return [sum(r in s for s in masks) for r in ROWS]

def validate(masks,k):
    n = len(masks)
    edges = [frozenset(i for i,s in enumerate(masks) if r not in s) for r in ROWS]
    assert len(set(edges)) == 7
    assert {len(edge) for edge in edges} == {k}
    for pair in choose(range(n),2):
        assert any(edge.isdisjoint(pair) for edge in edges)
    assert '145' in masks and '456' in masks
    assert n == (11*k)//6 + 1

assert all(set(a)&set(b) for a,b in choose(MASKS,2))
assert len(expand(LIFT))==11 and loads(expand(LIFT))==[5]*7
print('Orden',MASKS,'incremento',LIFT,'cargas',loads(expand(LIFT)))
for k,base in enumerate(BASES,3):
    masks = expand(base)
    before = loads(masks)
    target = len(masks)-k
    for r,load in zip(ROWS,before):
        assert load<=target
        missing=target-load
        for i,s in enumerate(masks):
            if missing>0 and s in ('167','257') and r not in s:
                masks[i]=''.join(sorted(s+r))
                missing-=1
        assert missing==0
    validate(masks,k)
    validate(masks+expand(LIFT),k+6)
    print('k',k,'base',base,'n',len(masks),'cargas iniciales',before,'exactas',loads(masks),'OK')

# Recuento independiente de soportes de 5, 6, 7 triples bajo las condiciones locales.
triples=[frozenset(x) for x in choose(ROWS,3)]
counts=Counter()
planes=[]
def enumerate_supports(selected,pool):
    size=len(selected)
    if size>=5:
        degrees=tuple(sorted(sum(r in t for t in selected) for r in ROWS))
        condition=(size==5 and all(len(a&b)==1 for a,b in choose(selected,2))
                   or size==6 and min(degrees)>=2
                   or size==7 and min(degrees)>=3)
        if condition:
            counts[size,degrees]+=1
            if size==7: planes.append(selected)
        if size==7: return
    for i,t in enumerate(pool):
        enumerate_supports(selected+[t],[a for a in pool[i+1:] if a&t])
enumerate_supports([],triples)
assert counts == {(5,(1,2,2,2,2,3,3)):630,(6,(2,2,2,3,3,3,3)):210,
                  (6,(2,2,2,2,2,2,6)):490,(7,(3,)*7):30}
print('Soportes etiquetados con las condiciones indicadas',dict(counts))
for plane in planes:
    for m in range(1,8):
        for subset in choose(ROWS,m):
            s=frozenset(subset)
            assert all(s&t for t in plane)==any(t<=s for t in plane)
    for D in plane:
        for t in triples:
            if all(t&line for line in plane if line!=D):
                assert t in plane or not t&D
print('Propiedades de bloqueo verificadas en los 30 planos')
