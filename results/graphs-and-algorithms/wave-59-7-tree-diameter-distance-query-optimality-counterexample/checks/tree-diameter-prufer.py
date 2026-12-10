from itertools import product,combinations
from functools import lru_cache
import sys
n=int(sys.argv[1]); E=list(combinations(range(n),2)); Q=len(E)
M=[[0]*n for _ in E]; W=[0]*Q
for i,P in enumerate(product(range(n),repeat=n-2)):
 adj=[[] for j in range(n)]; D=[1]*n
 for p in P:D[p]+=1
 for p in P:
  u=D.index(1);D[u]-=1;D[p]-=1;adj[u].append(p);adj[p].append(u)
 u,v=[j for j in range(n) if D[j]==1];adj[u].append(v);adj[v].append(u)
 dist=[]
 for u in range(n):
  d=[-1]*n;d[u]=0;a=[u]
  for x in a:
   for y in adj[x]:
    if d[y]<0:d[y]=d[x]+1;a.append(y)
  dist.append(d)
 ed=[dist[u][v] for u,v in E];d=max(ed)
 for j,k in enumerate(ed):
  M[j][k]|=1<<i
  if k==d:W[j]|=1<<i
@lru_cache(None)
def decide(S,k):
 if any(not(S&~w) for w in W):return True
 if k==0:return False
 options=[]
 for i,ms in enumerate(M):
  P=[S&m for m in ms if S&m]
  if len(P)>1: options.append((max(x.bit_count() for x in P),P))
 for _,P in sorted(options):
  if all(decide(T,k-1) for T in sorted(P,key=int.bit_count,reverse=True)):return True
 return False
S=(1<<(n**(n-2)))-1
for k in range(n-1,2*n-3):
 print(n,k,decide(S,k),decide.cache_info(),flush=True)
 if decide(S,k):break

if n==6:
 import json
 from pathlib import Path
 def strategy(mask,k):
  win=next((i for i,w in enumerate(W) if not(mask&~w)),None)
  if win is not None:return {"return":E[win]}
  assert k
  for i,ms in enumerate(M):
   P={str(d):mask&m for d,m in enumerate(ms) if mask&m}
   if len(P)>1 and all(decide(T,k-1) for T in P.values()):
    return {"ask":E[i],"answers":{d:strategy(T,k-1) for d,T in P.items()}}
  raise AssertionError("incorrect strategy budget")
 R={"ask":E[0],"answers":{str(d):strategy(m,6) for d,m in enumerate(M[0]) if m}}
 Path(__file__).with_name('tree-diameter-n6-strategy.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
