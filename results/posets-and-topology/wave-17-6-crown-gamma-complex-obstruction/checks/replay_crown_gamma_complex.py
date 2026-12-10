from itertools import combinations
from collections import Counter
import random,itertools

def matchings(E):
 def go(i,S,A,B):
  yield S,A,B
  for j in range(i,len(E)):
   u,v=E[j]
   if not (A|B)&((1<<u)|(1<<v)):
    yield from go(j+1,S+(j,),A|1<<u,B|1<<v)
 return go(0,(),0,0)

def canon(E):
 d={}
 for S,A,B in matchings(E):
  k=(A,B)
  if k not in d or S<d[k]:d[k]=S
 Q=set(d.values())
 for q in Q:
  assert all(q[:i]+q[i+1:] in Q for i in range(len(q)))
 return Q
for k in range(3,10):
 E=sorted((i,k+(i+j)%k) for i in range(k) for j in (0,1))
 M=Counter(len(S) for S,A,B in matchings(E))
 P=Counter(map(len,canon(E)))
 M[k]-=1
 assert P==M and P[k]==1
 assert P[1]==2*k and P[2]==k*(2*k-1)-2*k
 assert all(len({E[i][0] for i in S})==len(S) for S in canon(E))
rng=random.Random(4343501)
for _ in range(300):
 a,b=rng.randint(1,6),rng.randint(1,6)
 E=[(i,a+j) for i in range(a) for j in range(b) if rng.random()<0.45]
 Q=canon(E);d=max(map(len,Q))
 cover=next(set(S) for S in combinations(range(a+b),d) if all(u in S or v in S for u,v in E))
 color=[u if u in cover else v for u,v in E]
 assert len(set(color))<=d
 assert all(len({color[i] for i in S})==len(S) for S in Q)
tri=list(combinations(range(6),3))
E=list(combinations(range(6),2))
for F in combinations(E,9):
 H=set(F)
 assert sum(all(z in H for z in combinations(t,2)) for t in tri)!=1
print('7 crown gamma vectors; 300 canonical balanced complexes; 5005 six-vertex nine-edge graphs')
