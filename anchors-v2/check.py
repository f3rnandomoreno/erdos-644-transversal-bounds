"""Read the point sets directly. No generator routines enter the checks."""
from pathlib import Path
from itertools import combinations_with_replacement
from copy import deepcopy
import json

def check(p,reason):
    if not p:
        raise ValueError(reason)

def no_pair(rows,world,brute=False):
    check(len(rows)==7,"list length")
    parts={0:world}
    for i,row in enumerate(rows):
        new={}
        for mask,bits in parts.items():
            inside=bits&row
            absent=bits&~row
            if inside:
                new[mask]=inside
            if absent:
                new[mask|(1<<i)]=absent
        parts=new
    check(all(u&v for u,v in combinations_with_replacement(parts,2)),"pair survived")
    if brute:
        for i in range(world.bit_length()):
            partner=world
            for row in rows:
                if not (row>>i)&1:
                    partner &= row
            check(partner==0,"direct pair survived")
    return len(parts)

def examine(data,brute=False):
    b=data["lengths"]
    k=sum(b)
    h=2*sum(b[:4])
    check(len(b)==10 and min(b)>0 and sorted(b)==b and k>=97 and 4*h>3*k,"profile")
    B={}
    marks=0
    n=0
    for i,t in enumerate(t for t in range(1,64,2) if t.bit_count()==3):
        for label in (t,63-t):
            B[label]=(1<<(n+b[i]))-(1<<n)
            marks+=1<<n
            n+=b[i]
    check(n==2*k,"universe")
    world=(1<<n)-1
    anchor=[sum(B[t] for t in B if t&(1<<i)) for i in range(6)]
    check(all(a.bit_count()==k for a in anchor),"rank")
    check(all(B[t].bit_count()==B[63-t].bit_count() for t in B),"opposites")
    base=2*k+1
    coefficients=[base**20+base**(19-j) for j in range(20)]
    def score(F):
        v=[(F&z).bit_count()-z.bit_count()*int(bool(F&marks&z)) for z in B.values()]
        z=sum(c*x for c,x in zip(coefficients,v))
        leading=next((x for x in [sum(v),*v] if x),0)
        check((z>0)==(leading>0) and (z==0)==(leading==0),"sign encoding")
        return z
    upper=(1<<h)-1
    for a in anchor:
        check(score(a)==0 and a&upper,"anchor weight")
    def row(s):
        F=int(s,16)
        check(F>=0 and F&~world==0 and F.bit_count()==k,"row size")
        check(score(F)>0,"row weight")
        check(sum(bool(F&z) for z in B.values())>=13,"row spread")
        check(F&upper,"upper witness")
        check(score(world^F)==-score(F),"complement")
        return F
    check({int(t) for t in data["triples"]}==set(B),"all triples")
    for t,extra in data["triples"].items():
        ref=[r for i,r in enumerate(anchor) if (int(t)>>i)&1]
        no_pair(ref+[row(s) for s in extra],world,brute)
    no_pair([row(s) for s in data["free"]],world,brute)
    for veto,F in data["replies"]:
        V=int(veto,16)
        check(V.bit_count()==h-1 and V>=0 and V & ~world==0,"veto")
        check(row(F)&V==0,"reply")
    check(len(data["replies"])==4,"veto count")
    return h

def quartets():
    tags=[i for i in range(64) if i.bit_count()==3]
    checks=0
    for A in [i for i in range(64) if i.bit_count()==4]:
        for P in [i for i in range(64) if i.bit_count()==2 and i&A==i and i<A-i]:
            Q=A-P
            relevant=[t for t in tags if t&P==P or t&Q==Q]
            check(len(relevant)==8,"neighbour count")
            check(all(any(t&(1<<j) for t in relevant) for j in range(6)),"anchor hits")
            checks+=1
    check(checks==45,"quartet count")
    return checks

def rejects(data,reason):
    try:
        examine(data)
    except ValueError as exc:
        check(str(exc)==reason,"wrong rejection")
    else:
        raise ValueError("missing rejection")
    print("Rejected",reason)

def samples():
    from importlib.util import spec_from_file_location,module_from_spec
    spec=spec_from_file_location("witness",Path(__file__).with_name("witness.py"))
    w=module_from_spec(spec)
    spec.loader.exec_module(w)
    cert=json.loads(Path(__file__).with_name("k97.json").read_text())
    check(cert==w.make(w.balanced(97)),"canonical serialization")
    examine(cert,True)
    a=deepcopy(cert)
    a["free"][0]=hex(int(a["free"][0],16)^((1<<194)-1))
    rejects(a,"row weight")
    b=deepcopy(cert)
    b["free"]=[b["free"][0]]*7
    rejects(b,"pair survived")
    c=deepcopy(cert)
    c["triples"].pop("7")
    rejects(c,"all triples")
    profiles=[w.balanced(k) for k in [*range(97,401),1120,2240,3360,4480,11200]]
    profiles.extend([[8,9,10,10,10,10,10,10,10,10],[10]*9+[15],[16]*7+[17,17,18]])
    for profile in profiles:
        k=sum(profile)
        h=examine(w.make(profile),k in [97,98,99,100,1120])
        if max(profile)-min(profile)<=1:
            m,r=divmod(k,10)
            check(h==8*m+2*max(0,r-6),"balanced formula")
    print(len(profiles),"profiles,",len(profiles)*21,"seven-row failures,",len(profiles)*4,"veto replies")
    print(quartets(),"quartet requirements")
    print("All construction tests passed.")

if __name__=="__main__":
    samples()
