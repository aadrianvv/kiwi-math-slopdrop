from itertools import permutations, combinations
from math import comb
# minimal lcm of cycle pair products
M=[(2,0,0,0,0),(0,2,0,0,0),(0,0,2,0,0),(0,0,0,2,0),(1,0,0,0,1),(0,1,0,0,1),(0,0,1,1,0)]
mn=100
for n in range(3,8):
 for cyc in permutations(range(7),n):
  if cyc[0]!=min(cyc) or cyc[1]>cyc[-1]: continue
  ex=[tuple(a+b for a,b in zip(M[i],M[j])) for i,j in zip(cyc,cyc[1:]+cyc[:1])]
  mn=min(mn,sum(map(max,zip(*ex))))
print('cycle minimum',mn)
assert mn==6
# terminal 3 rows, 7 columns, degree 2 forms, twist -1; prime rank
def mons(n):
 return [(i,j,n-i-j) for i in range(n+1) for j in range(n-i+1)]
rows=list(combinations(range(3),2))+[(i,i) for i in range(3)]
out=[(pair,e) for pair in rows for e in mons(3)]
idx={z:i for i,z in enumerate(out)}; C=[]; seed=63841; F={}
for i in range(3):
 for a in range(7):
  for u in mons(2):
   seed=(1664525*seed+1013904223)%2**32
   F[i,a,u]=seed%1009
for j in range(3):
 for a in range(7):
  for b in mons(1):
   v=[0]*60
   for i in range(3):
    for u in mons(2):
     v[idx[tuple(sorted((i,j))),tuple(x+y for x,y in zip(u,b))]]+=F[i,a,u]
   C.append(v)
R={}
for v in C:
 v=[x%1009 for x in v]
 for i in range(60):
  if not v[i]: continue
  if i not in R:
   d=pow(v[i],-1,1009); R[i]=[x*d%1009 for x in v]; break
  d=v[i]; v=[(a-d*b)%1009 for a,b in zip(v,R[i])]
print('terminal rank',len(R))
assert len(R)==60
