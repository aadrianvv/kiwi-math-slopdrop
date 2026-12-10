from itertools import product, permutations, combinations
from functools import lru_cache
import random,heapq

def prufer(seq):
 n=len(seq)+2
 d=[1]*n
 for x in seq:d[x]+=1
 h=[x for x in range(n) if d[x]==1];heapq.heapify(h)
 E=[]
 for x in seq:
  y=heapq.heappop(h)
  E.append(tuple(sorted((x,y))))
  d[x]-=1
  if d[x]==1:heapq.heappush(h,x)
 E.append(tuple(sorted(h)))
 return E

def adj(n,E):
 A=[set() for _ in range(n)]
 for u,v in E:A[u].add(v);A[v].add(u)
 return A
def treecode(A):
 def rooted(v,p):
  return "("+''.join(sorted(rooted(x,v) for x in A[v] if x!=p))+")"
 return min(rooted(v,-1) for v in range(len(A)))
def match(U):
 @lru_cache(None)
 def go(F):
  if not F:return True
  u=(F&-F).bit_length()-1
  return any((F>>v&1) and go(F^(1<<u)^(1<<v)) for v in U[u])
 return go((1<<len(U))-1)
def ham(U):
 n=len(U)
 @lru_cache(None)
 def go(x,F):
  if not F:return 0 in U[x]
  for y in sorted(U[x],key=lambda y:len(U[y])):
   if F>>y&1 and go(y,F^(1<<y)):return True
  return False
 return go(0,(1<<n)-2)

def exact(n,E):
 # Every group of orders 4--7: cyclic, and the Klein group at 4.
 edgeidx={e:i for i,e in enumerate(combinations(range(n),2))}
 hosts=[]
 for cyc in ([True,False] if n==4 else [True]):
  op=(lambda x,y:(x+y)%n) if cyc else (lambda x,y:x^y)
  inv=(lambda x:(-x)%n) if cyc else (lambda x:x)
  for s in range(1,1<<n):
   if s&1 or any((s>>j&1)!=(s>>inv(j)&1) for j in range(1,n)):continue
   H={(min(i,op(i,j)),max(i,op(i,j))) for i in range(n) for j in range(1,n) if s>>j&1}
   A=adj(n,H);Q=[0];seen={0}
   for v in Q:
    for u in A[v]-seen:Q.append(u);seen.add(u)
   if len(seen)==n:hosts.append(sum(1<<edgeidx[e] for e in H))
 m=len(E); valp=vale=n*n
 for P in permutations(range(1,n)):
  f=(0,)+P
  e=sum(1<<edgeidx[tuple(sorted((f[u],f[v])))] for u,v in E)
  for h in hosts:
   if not(e&~h):valp=min(valp,h.bit_count()-m)
   vale=min(vale,(e^h).bit_count())
 return valp,vale

rng=random.Random(613927);small=large=0
for n in range(4,8):
 unique={}
 for s in product(range(n),repeat=n-2):
  E=prufer(s);unique.setdefault(treecode(adj(n,E)),E)
 plus=[];edit=[]
 for E in unique.values():
  p,z=exact(n,E);D=max(map(len,adj(n,E)))
  if p==(n-1)*(n-2)//2:plus.append(D)
  if z==2*n-5:edit.append(D)
  if n==7 and D==n-2:assert z==2*n-7
  small+=1
 assert sorted(plus)==([n-1] if n%2==0 else [n-2,n-1]),(n,plus)
 assert edit==[n-1],(n,edit)
for n in range(8,50):
 for k in range(30):
  E=prufer([rng.randrange(n) for _ in range(n-2)]);A=adj(n,E)
  D=max(map(len,A));U=[set(range(n))-B-{v} for v,B in enumerate(A)]
  if n%2==0:assert match(U)==(D<n-1)
  elif n<=21:assert ham(U)==(D<=n-3)
  else:
   low=sorted(map(len,U));assert all(low[j-1]>j for j in range(1,(n+1)//2))
  large+=1
print(small,'exact tree/Cayley host censuses;',large,'complement matching, Hamiltonicity, or Pósa profile replays')
