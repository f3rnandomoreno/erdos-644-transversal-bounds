from collections import Counter
import sys
ncounts,mcounts,tcounts=Counter(),Counter(),Counter()
total=raw=0
roots=[]
for i,l in enumerate(open(sys.argv[1])):
 h,n,m,*edges,t=l.split()
 n,m,t=int(n),int(m),int(t)
 assert h=='N' and m==len(edges) and 1<=m<63 and n+4<64
 F=list(map(int,edges))
 assert len(set(F))==m
 if m==1: roots.append((i,l))
 U=0
 for e in F:
  assert e>=1 and e.bit_count()==4 and e&t
  U|=e
 assert (t&~U)==0 and U==2**n-1 and 0<=t and t.bit_count()<=3
 ncounts[n]+=1;mcounts[m]+=1;tcounts[t.bit_count()]+=1
 cols=Counter(tuple(e>>x&1 for e in F) for x in range(n) if t>>x&1==0)
 d=[1,0,0,0,0]; v=[1,0,0,0,0]
 for c in cols.values():
  d=[sum(d[max(0,j-c):j+1]) for j in range(5)]
  for _ in range(c):v=[1]+[v[j]+v[j-1] for j in range(1,5)]
 total+=sum(d); raw+=sum(v)
print(i+1, roots, total, raw)
print(ncounts,mcounts,tcounts)
