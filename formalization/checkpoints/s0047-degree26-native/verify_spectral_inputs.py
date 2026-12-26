#!/usr/bin/env python3
"""Recompute exact bounds from FiniteAtlas26Data.lean. Run with Python 3 and an optional path
to the formalization directory. This is a diagnostic, not a Lean certificate."""
import ast,sys,re,collections
from pathlib import Path
from functools import lru_cache
from itertools import accumulate
from math import factorial,prod
root=(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[2])/'KiwiLean'/'S0047'
n=26; src=(7,6,4,4,2,2,1); meta=(root/'FiniteAtlas26Data.lean').read_text()
xvals=dict(ast.literal_eval(re.search(r'^def X.*? #(.+?) \(insertionDesc u\)',meta,re.M)[1]))
lim=dict(ast.literal_eval(re.search(r'^def limit.*? #(.+?) v\)\.toNat',meta,re.M)[1]))
order=[(tuple(ast.literal_eval(c)),int(w),int(a),int(b)) for c,w,a,b in re.findall(r'⟨(\[[\d,]+\]),(-?\d+),(-?\d+),(-?\d+)⟩',meta)]
U=tuple(int(i) for i in re.search(r'def U .*? if p then (\d+) else (\d+)',meta).groups())
def code(u):return sum(1<<(i-1) for i in accumulate(u))
def part(n,k):
 if n==0:yield ()
 for j in range(1,min(n,k)+1):
  for tail in part(n-j,j): yield (j,)+tail
P=list(part(26,26));assert len(P)==2436
def wgt(c):return factorial(26)//prod(k**a*factorial(a) for k,a in collections.Counter(c).items())
def X(c):return xvals.get(code([z for z in c if z>1]),0)
def sq(c):return tuple(sorted([x for k in c for x in ((k//2,k//2) if k%2==0 else (k,))],reverse=True))
def sums(c):
 w=wgt(c);z=X(c);s=X(sq(c));return (w*z*z,w*(z*z+s)**2,w*(z*z-s)**2)
assert tuple(map(sum,zip(*map(sums,P))))==(factorial(26),*U)
@lru_cache(None)
def geom(u,k):
 L=len(u);r=u+(0,); Z=[]
 for a in range(L):
  for b in range(a,L):
   d=r[a]+b-a-k
   if r[b+1]<=d<r[b]:
    v=tuple(i for i in u[:a]+tuple(x-1 for x in u[a+1:b+1])+(d,)+u[b+1:] if i>0)
    assert sum(v)==sum(u)-k and all(a>=b for a,b in zip(v,v[1:]))
    Z.append((v,(-1)**(b-a)))
 return Z
@lru_cache(None)
def dim(v):return factorial(sum(v))//prod(v[i]-j+sum(w>j for w in v)-i-1 for i in range(len(v)) for j in range(v[i]))
@lru_cache(None)
def val(u,c):
 if not c or c[0]==1:return dim(u)
 return sum(sign*val(v,c[1:]) for v,sign in geom(u,c[0]))
@lru_cache(None)
def cost(u,c):
 if sum(c)<=10:return 1
 if c[0]==1:return max(1,sum(u)//12)
 return 1+sum(cost(v,c[1:]) for v,_ in geom(u,c[0]))
for c in P:
 if X(c)!=0:assert X(c)==val(src,c)
def exempt(v):return len(v)<=6 or len(v)>=23 or v[0]>=max(2,v[1])+4 or v[0]==1
def trans(v):return tuple(sum(y>j for y in v) for j in range(v[0]))
need=collections.Counter();neededtarget=0
for c in P:
 if X(c):need[src,c]+=1
for v in P:
 if exempt(v):continue
 cut=order[:lim[code(v)]]
 u=trans(v) if len(v)>v[0] else v
 sx,sy,corrA,corrB=0,0,0,0; exA,exB=0,0
 for c,w,A,B in cut:
  z=val(u,c)*((-1)**(26+len(c)) if u!=v else 1);need[u,c]+=1
  corrA+=w*A*z;corrB+=w*B*z;sy+=w*z*z;exA+=w*A*A;exB+=w*B*B
 assert corrA>0 and corrB>0 and (U[0]-exA)*(factorial(26)-sy)<corrA*corrA and (U[1]-exB)*(factorial(26)-sy)<corrB*corrB
 neededtarget+=1
# Cache just the nontrivial expensive nodes; fallback is the honest evaluator.
# The cheap remainders incur bounded work, including any terminal lookups.
nodes=set();hits=collections.Counter()
def visit(u,c):
 hits[u,c]+=1
 if (u,c) in nodes:return
 nodes.add((u,c))
 if sum(c)>10 and c[0]>1:
  for v,_ in geom(u,c[0]): visit(v,c[1:])
for u,c in need:visit(u,c)
print('INTEGER VERIFY',len(P),'class norm and energy',len(xvals),'nonzero source,',neededtarget,'target prefixes;',len(need),'unique queries and',len(nodes),'DAG states',flush=True)
print("Source Plancherel sum:",factorial(26));print("Unnormalized signed energies, symmetric / exterior:",*U);print("All assertions passed; not a kernel replay.")
