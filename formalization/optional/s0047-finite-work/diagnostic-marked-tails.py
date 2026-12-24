"""Bounded S_10,...,S_64 numerical diagnostic, not part of kernel evidence.

Cycle marking followed by symmetric-group Specht orthogonality and the two
Frobenius-Schur signs. Compare against the full independent class table in
the small degrees; no dependencies beyond Python.
"""
from functools import cache
from fractions import Fraction
from itertools import zip_longest
from pathlib import Path
from collections import Counter
import math,re,sys,time
@cache
def parts(n,k=64):
 if not n:return [()]
 return [(j,)+r for j in range(min(k,n),0,-1) for r in parts(n-j,j)]
@cache
def tr(x):return tuple(sum(1 for v in x if v>=i) for i in range(1,(x[0] if x else 0)+1))
@cache
def z(x):return math.prod((j**v)*math.factorial(v) for j,v in Counter(x).items())
@cache
def dim(a):
 d=math.factorial(sum(a))
 for i,x in enumerate(a):
  for j in range(x): d//=x-j+tr(a)[j]-i-1
 return d
@cache
def char(a,pi):
 if not pi:return 1
 if pi[0]==1:return dim(a)
 return sum(w*char(b,pi[1:]) for b,w in strips(a,pi[0]))
@cache
def sq(pi):
 return tuple(sorted((i for l in pi for i in ((l,) if l%2 else (l//2,)*2)),reverse=True))
@cache
def strips(A,k):
 h=len(A);b=[v+h-i-1 for i,v in enumerate(A)];out=[]
 for i,v in enumerate(b):
  u=v-k
  if u<0 or u in b:continue
  t=sorted(b[:i]+b[i+1:]+[u],reverse=True)
  c=tuple(v-h+k+1 for k,v in enumerate(t) if v-h+k+1>0)
  out.append((c,(-1)**(t.index(u)-i)))
 return tuple(out)
@cache
def descend(A,eta):
 if not eta:return {A:1}
 b=Counter()
 for l,s in strips(A,eta[0]):
  for v,k in descend(l,eta[1:]).items():b[v]+=s*k
 return {v:k for v,k in b.items() if k}
@cache
def eps(v):
 return (-1)**((sum(v)-sum(x>i for i,x in enumerate(v)))//2)
@cache
def moment(A,eta,dual):
 b=descend(A,eta);c=descend(A,sq(eta));sg=(-1)**(sum(eta)-len(eta)) if dual else 1
 g=sum((v*b.get(tr(u),0) if dual else v*v) for u,v in b.items())
 t=sum(v*eps(u) for u,v in c.items() if u==tr(u)) if dual else sum(c.values())
 return (Fraction(sg*g,z(eta)),Fraction(sg*t,z(eta)))
def pair(A,T,dual):
 k=sum(T); G=F=0
 for a in range(k+1):
  vs=[v for v in parts(a) if all(0<=x-y<=1 for x,y in zip_longest(T,v,fillvalue=0))]
  for eta in parts(a):
   c=(-1)**(k-a)*sum(char(v,eta) for v in vs)
   if c:
    g,t=moment(A,eta,dual);G+=c*g;F+=c*t
 u=(G+F)/2;v=(G-F)/2
 assert u.denominator==v.denominator==1 and min(u,v)>=0
 return int(u),int(v)
def slow(A,t):
 n=sum(A);g=f=0
 for c in parts(n):
  v=char(t,c);g+=Fraction(v*char(A,c)**2,z(c));f+=Fraction(v*char(A,sq(c)),z(c))
 return (g+f)/2,(g-f)/2
sources = {10: (4, 3, 2, 1), 11: (4, 3, 3, 1), 12: (5, 3, 2, 1, 1), 13: (5, 3, 3, 1, 1), 14: (5, 4, 2, 2, 1), 15: (5, 4, 3, 2, 1), 16: (6, 4, 2, 2, 1, 1), 17: (6, 4, 3, 2, 1, 1), 18: (7, 4, 2, 2, 1, 1, 1), 19: (6, 5, 3, 2, 2, 1), 20: (7, 5, 2, 2, 2, 1, 1), 21: (7, 5, 3, 2, 2, 1, 1), 22: (6, 5, 4, 4, 2, 1), 23: (7, 5, 4, 3, 2, 1, 1), 24: (7, 5, 4, 4, 2, 1, 1), 25: (8, 5, 4, 3, 2, 1, 1, 1), 26: (7, 6, 4, 4, 2, 2, 1), 27: (8, 6, 4, 3, 2, 2, 1, 1), 28: (7, 6, 5, 4, 3, 2, 1), 29: (8, 6, 5, 3, 3, 2, 1, 1), 30: (8, 6, 5, 4, 3, 2, 1, 1), 31: (9, 6, 5, 3, 3, 2, 1, 1, 1), 32: (9, 6, 5, 4, 3, 2, 1, 1, 1), 33: (9, 7, 5, 3, 3, 2, 2, 1, 1), 34: (9, 7, 5, 4, 3, 2, 2, 1, 1), 35: (10, 7, 5, 3, 3, 2, 2, 1, 1, 1), 36: (9, 7, 6, 4, 3, 3, 2, 1, 1), 37: (10, 7, 6, 3, 3, 3, 2, 1, 1, 1), 38: (9, 7, 6, 5, 4, 3, 2, 1, 1), 39: (9, 7, 6, 5, 5, 3, 2, 1, 1), 40: (10, 7, 6, 5, 4, 3, 2, 1, 1, 1), 41: (10, 7, 6, 5, 5, 3, 2, 1, 1, 1), 42: (10, 8, 6, 5, 4, 3, 2, 2, 1, 1), 43: (10, 8, 6, 5, 5, 3, 2, 2, 1, 1), 44: (11, 8, 6, 5, 4, 3, 2, 2, 1, 1, 1), 45: (10, 8, 7, 5, 5, 3, 3, 2, 1, 1), 46: (11, 8, 7, 5, 4, 3, 3, 2, 1, 1, 1), 47: (10, 8, 7, 6, 5, 4, 3, 2, 1, 1), 48: (11, 9, 7, 5, 4, 3, 3, 2, 2, 1, 1), 49: (11, 8, 7, 6, 5, 4, 3, 2, 1, 1, 1), 50: (11, 9, 7, 6, 4, 4, 3, 2, 2, 1, 1), 51: (11, 9, 7, 6, 5, 4, 3, 2, 2, 1, 1), 52: (12, 9, 7, 6, 4, 4, 3, 2, 2, 1, 1, 1), 53: (12, 9, 7, 6, 5, 4, 3, 2, 2, 1, 1, 1), 54: (12, 9, 8, 6, 4, 4, 3, 3, 2, 1, 1, 1), 55: (12, 9, 8, 6, 5, 4, 3, 3, 2, 1, 1, 1), 56: (12, 10, 8, 6, 4, 4, 3, 3, 2, 2, 1, 1), 57: (12, 10, 8, 6, 5, 4, 3, 3, 2, 2, 1, 1), 58: (13, 10, 8, 6, 4, 4, 3, 3, 2, 2, 1, 1, 1), 59: (12, 10, 8, 7, 5, 4, 4, 3, 2, 2, 1, 1), 60: (12, 9, 8, 7, 6, 6, 4, 3, 2, 1, 1, 1), 61: (12, 10, 8, 7, 6, 5, 4, 3, 2, 2, 1, 1), 62: (12, 10, 8, 7, 6, 6, 4, 3, 2, 2, 1, 1), 63: (13, 10, 8, 7, 6, 5, 4, 3, 2, 2, 1, 1, 1), 64: (13, 10, 8, 7, 6, 6, 4, 3, 2, 2, 1, 1, 1)}
kmax=int(sys.argv[1]) if len(sys.argv)>1 else 5
N=list(map(int,sys.argv[2:])) or [10,11,12,64]
assert 0 <= kmax <= 8 and all(10 <= n <= 64 for n in N)
for n in N:
 A=sources[n]; tot=0;minp=None; rset={}; start=time.monotonic()
 for k in range(min(kmax,n//2)+1):
  for T in parts(k):
   t=(n-k,)+T
   for dual in (False,True):
    v=tr(t) if dual else t; uv=pair(A,T,dual)
    assert sum(uv)>0
    if n<=12:assert uv==slow(A,v),(n,A,v,uv,slow(A,v))
    if v in rset:assert rset[v]==uv
    rset[v]=uv
    if v not in ((n,), (n-1,1), (n-2,2), (1,)*n):
     assert min(uv)>0,(v,uv);minp=min(uv) if minp is None else min(minp,min(uv))
 print(n,'labels',len(rset),'min required double',minp,'hard tail example',((n-kmax,)+(1,)*kmax),rset.get((n-kmax,)+(1,)*kmax),'dual',rset.get(tr((n-kmax,)+(1,)*kmax)), 'secs',round(time.monotonic()-start,3),flush=True)
 descend.cache_clear();strips.cache_clear();moment.cache_clear()
