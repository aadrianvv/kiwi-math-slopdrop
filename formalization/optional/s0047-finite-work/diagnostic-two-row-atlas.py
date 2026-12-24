"""Numerical audit of the published 55-source two-row decomposition DAG (not the Lean replay)."""
from functools import lru_cache as memo
from itertools import product,zip_longest
from collections import Counter
import math,re,sys,time
from pathlib import Path
M=memo(None)
@M
def parts(n,k=999):
 if n==0:return [()]
 return [(j,)+r for j in range(min(k,n),0,-1) for r in parts(n-j,j)]
@M
def tr(x):return tuple(sum(1 for v in x if v>=i) for i in range(1,(x[0] if x else 0)+1))
@M
def z(x):return math.prod((j**v)*math.factorial(v) for j,v in Counter(x).items())
@M
def dim(a):
 d=math.factorial(sum(a))
 for i,x in enumerate(a):
  for j in range(x): d//=x-j+tr(a)[j]-i-1
 return d
@M
def char(a,pi):
 if not pi:return 1
 if pi[0]==1:return dim(a)
 h=len(a); b=[v+h-i-1 for i,v in enumerate(a)]; ans=0
 for i,v in enumerate(b):
  u=v-pi[0]
  if u<0 or u in b:continue
  t=sorted(b[:i]+b[i+1:]+[u],reverse=True)
  c=tuple(v-h+k+1 for k,v in enumerate(t) if v-h+k+1>0)
  ans+=(-1)**(t.index(u)-i)*char(c,pi[1:])
 return ans
@M
def sq(pi):
 return tuple(sorted((i for l in pi for i in ((l,) if l%2 else (l//2,)*2)),reverse=True))
import gzip,base64,json,ast
here=Path(__file__).resolve().parent
raw=gzip.decompress(base64.b64decode((here/'diagnostic-two-row-atlas.b64').read_bytes()));tree=json.loads(raw)
source=(here.parent.parent/'KiwiLean/S0047/FiniteSources.lean').read_text().split('private def sourceTable : List (List ℕ) :=')[1].split('private theorem')[0]
rows=ast.literal_eval(re.search(r'(\[\s*\[.*?\]\s*\])',source,re.S)[1])
assert len(rows)==55
@M
def rank(a,j,p):
 n=sum(a); f=math.factorial(n);target=(n-j,j) if j else (n,)
 v=sum(f//z(q)*char(target,q)*(char(a,q)**2+(-1)**p*char(a,sq(q))) for q in parts(n));assert v>=0 and v%(2*f)==0
 return v//(2*f)
seen=[];cnt=Counter()
for i,(a,j,p,rule) in enumerate(tree['nodes']):
 a=tuple(a);n=sum(a); assert all(x>0 for x in a) and list(a)==sorted(a,reverse=True) and 2*j<=n and p in (0,1)
 k=rule[0];cnt[k]+=1
 if k=='zero':assert j==p==0
 elif k=='leaf':assert n<=14 and rank(a,j,p)>0
 else:
  assert k in ('vm','hm') and 0<=rule[1]<i and 0<=rule[2]<i
  b,j1,p1=seen[rule[1]];c,j2,p2=seen[rule[2]]
  shape=tuple(sorted(b+c,reverse=True)) if k=='vm' else tuple(x+y for x,y in zip_longest(b,c,fillvalue=0))
  assert (a,j,p)==(shape,j1+j2,p1^p2)
 seen.append((a,j,p))
assert set(tree['terms'])==set(map(str,range(10,65)))
covered=0
for n,a in enumerate(rows,10):
 t=tree['terms'][str(n)];expected={f'{j}:{p}':(tuple(a),j,p) for j in range(1+n//2) for p in (0,1) if not(p and j<3)}
 assert t.keys()==expected.keys() and all(seen[t[k]]==v for k,v in expected.items());covered+=len(t)
print('Independent two-row numerical atlas: %d prescribed degrees, %d labelled outcomes, %d nodes, %d nontrivial exact leaves.'%(len(rows),covered,len(seen),cnt['leaf']))
