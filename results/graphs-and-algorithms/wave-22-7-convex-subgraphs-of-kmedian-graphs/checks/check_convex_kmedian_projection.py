from itertools import combinations
from functools import reduce
from operator import or_
from random import Random

def make(n,E,m):
 G=[0]*n
 for t,(i,j) in enumerate(E):
  if m>>t&1:G[i]|=1<<j;G[j]|=1<<i
 return G
def test(G):
 n=len(G);allv=(1<<n)-1;V=range(n)
 D=[[n+1]*n for _ in V]
 for r in V:
  seen=0;fr=1<<r;dist=0
  while fr:
   pts=[i for i in V if fr>>i&1]
   for i in pts:D[r][i]=dist
   seen|=fr;fr=reduce(or_,(G[i] for i in pts),0)&~seen;dist+=1
  if seen!=allv:return 0,0
 I=[[sum(1<<w for w in V if D[x][w]+D[w][y]==D[x][y]) for y in V] for x in V]
 pairs=list(combinations(V,2))
 med=[r for r in V if all((I[r][x]&I[r][y]&I[x][y]).bit_count()==1 for x,y in pairs)]
 if not med:return 0,0
 visited=0;outer=0
 for mask in range(1,allv+1):
  P=[i for i in V if mask>>i&1]
  L=list(combinations(P,2))
  if any(I[x][y]&~mask for x,y in L):continue
  for r in med:
   g=min(P,key=lambda x:D[r][x])
   assert sum(D[r][x]==D[r][g] for x in P)==1
   assert all(D[r][x]==D[r][g]+D[g][x] for x in P)
   assert all(I[r][x]&I[r][y]&I[x][y]==I[g][x]&I[g][y]&I[x][y] for x,y in L)
   visited+=1;outer+=int(not(mask>>r&1))
 return visited,outer

R=Random(230406453);cases=[]
for n in range(1,6):
 E=list(combinations(range(n),2))
 cases.extend(make(n,E,m)for m in range(1<<len(E)))
for i in range(800):
 n=7+i%3;a=n//2
 E=[(j,k) for j in range(a) for k in range(a,n)]
 cases.append(make(n,E,R.getrandbits(len(E))))
# Include Q3 minus a vertex, known nonmodular and 4-median.
C=[(j,k) for j,k in combinations(range(7),2) if (j^k).bit_count()==1]
cases.append(make(7,C,(1<<len(C))-1))
s=[test(g)for g in cases];nv,no=map(sum,zip(*s))
assert no>0 and test(cases[-1])[1]>0
print(f'PASS {nv} medico/convex-set projection checks, {no} with the medico outside the set, {len(cases)} graphs screened')
