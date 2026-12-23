"""Generate exact incomplete-source and identity-only target certificate data (not trusted)."""
from pathlib import Path
import math,collections,functools,sys
D=(13,10,8,7,6,6,4,3,2,2,1,1,1); N=math.factorial(64)
@functools.lru_cache(None)
def parts(n,k=999):
 if not n:return [()]
 return [(j,)+r for j in range(min(k,n),1,-1) for r in parts(n-j,j)]
def dec(a,k):
 h=len(a);b=[v+h-i-1 for i,v in enumerate(a)]
 for i,x in enumerate(b):
  y=x-k
  if y<0 or y in b:continue
  t=sorted(b[:i]+b[i+1:]+[y],reverse=True);yield (-1)**(t.index(y)-i),tuple(v-h+j+1 for j,v in enumerate(t) if v-h+j+1>0)
def dim(a):
 d=math.factorial(sum(a)); return d//math.prod(x-j+sum(y>j for y in a[i+1:]) for i,x in enumerate(a) for j in range(x))
def power2(c):return tuple(sorted((j for a in c for j in ((a//2,)*2 if a%2==0 else (a,)) if j>1),reverse=True))
def weight(c):return N//(math.factorial(64-sum(c))*math.prod(a**m*math.factorial(m) for a,m in collections.Counter(c).items()))
def data(L):
 table={}
 def visit(u,c):
  if (u,c) not in table:table[u,c]=sum(s*visit(v,c[1:]) for s,v in dec(u,c[0])) if c else dim(u)
  return table[u,c]
 cs=[c for s in range(L+1) for c in parts(s)]
 rows=[(c,weight(c),visit(D,c),visit(D,power2(c))) for c in cs]
 source=dim(D);Z=max(math.factorial(64-s)*2**s*math.factorial(s//2) for s in range(L+1,65))
 Cap=math.isqrt(N*1741630); E=sum(w*x*x for c,w,x,q in rows); B=2*(Z*(N-E)+Cap*N)
 vals={}
 for sig in (1,-1):
  H=source**2+sig*source;U=sum(w*(x*x+sig*q)**2 for c,w,x,q in rows)+B
  d=1+math.isqrt((U-H**2)*N//U); assert U*d*d>(U-H**2)*N
  vals[sig]=(U,d)
 return table,rows,Z,Cap,E,B,vals
if __name__=='__main__':
 for L in (8,10,12):
  T,R,Z,M,E,B,V=data(L)
  print('K',L,'classes',len(R),'MN nodes',len(T),'terminal hook dimensions',sum(not c for u,c in T),'D dim',dim(D),'thresholds:',[v[1] for v in V.values()],'D certified',all(v[1]<=dim(D) for v in V.values()))
