from itertools import product,combinations
from random import Random
from math import ceil
rng=Random(519014)
def le(x,y):return all(a<=b for a,b in zip(x,y))
def vec(P,L,x,m,d):
 return tuple(max((a for a in range(1,m+1) if L[(m,)*i+(a,)+(m,)*(d-i-1)]<L[x]),default=0) for i in range(d))
def chainlift(P,I,restr):
 # One coordinate in I varies; all other I coordinates fixed.
 def key(x):
  b=tuple(x[i] for i in I)
  ix=b[-1] if all(a<=z for a,z in zip(restr,b)) else 0
  ischain=bool(ix) and b[:-1]==restr
  return ix,not ischain,b,x
 return {x:i for i,x in enumerate(sorted(P,key=key))}
def randLE(P):
 rem=set(P);L={}
 while rem:
  choices=sorted(x for x in rem if all(tuple(x[j]-(i==j) for j in range(len(x))) not in rem for i in range(len(x)) if x[i]>1))
  x=rng.choice(choices);L[x]=len(L);rem.remove(x)
 return L
construct=witness=normal=0
for m,d in ((2,2),(3,2),(3,3),(4,3),(3,4),(2,5),(3,5)):
 P=list(product(range(1,m+1),repeat=d))
 ex=[randLE(P) for _ in range(6)]
 for L in ex:
  X=sorted(P,key=L.get);vs=[vec(P,L,x,m,d) for x in X]
  assert all(le(v,w) for v,w in zip(vs,vs[1:]))
  assert len(set(vs))<=d*(m-1)+1
  for x,v in zip(X,vs):assert all(a<b for a,b in zip(v,x))
 for j in range(1,d+1):
  groups=[tuple(range(i,d,j)) for i in range(j)]
  os=[{R:chainlift(P,I,R) for R in product(range(1,m+1),repeat=len(I)-1)} for I in groups]
  assert sum(map(len,os))<=j*m**(ceil(d/j)-1)
  for x in P:
   cert=[O[tuple(x[i] for i in I[:-1])] for I,O in zip(groups,os)]
   vv=[vec(P,L,x,m,d) for L in cert]
   assert tuple(max(t) for t in zip(*vv))==tuple(a-1 for a in x)
   assert all(le(x,y)==all(L[x]<=L[y] for L in cert) for y in P)
   construct+=len(P)
  for _ in range(30):
   Ls=rng.sample(ex,j)
   for x in rng.sample(P,min(12,len(P))):
    vv=[vec(P,L,x,m,d) for L in Ls]
    cond=tuple(max(t) for t in zip(*vv))==tuple(a-1 for a in x)
    assert cond==all(le(x,y)==all(L[x]<=L[y] for L in Ls) for y in P)
    witness+=1
# Force some charts where non-tight points can break order; ensure the
# normalization preserves every element that happened to be tight.
for m,d in ((2,3),(3,3),(2,4)):
 P=list(product(range(1,m+1),repeat=d))
 for j in range(1,d+1):
  for _ in range(30):
   Ls=[randLE(P) for k in range(j)]
   for L in Ls:
    x,y=rng.sample(P,2);L[x],L[y]=L[y],L[x]
   T=[x for x in P if all(le(x,y)==all(L[x]<=L[y] for L in Ls) for y in P)]
   PL=randLE(P);out=[]
   for L in Ls:
    Ts=sorted(T,key=L.get);I={t:k+1 for k,t in enumerate(Ts)}
    def key(x):
     return (I[x],False,0) if x in I else (max((I[t] for t in T if le(t,x)),default=0),True,PL[x])
    out.append({x:i for i,x in enumerate(sorted(P,key=key))})
   assert all(not le(x,y) or all(L[x]<=L[y] for L in out) for x in P for y in P)
   assert all(le(x,y)==all(L[x]<=L[y] for L in out) for x in T for y in P)
   normal+=1
print(construct,'constructed comparisons;',witness,'random certificate equivalences;',normal,'arbitrary chart normalizations')
