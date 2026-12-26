"""Independent integer character calculation for the two exceptional sign checks in degree 27."""
from collections import Counter
from functools import cache
from math import factorial,prod
from pathlib import Path
import re, sys
@cache
def parts(n,k):
 if n==0: return ((),)
 if not k: return ()
 return parts(n,k-1)+tuple((k,)+r for r in parts(n-k,k)) if k<=n else parts(n,n)
@cache
def char(l,r):
 if not r: return int(not l)
 k,*rest=r
 b=tuple(v+len(l)-i-1 for i,v in enumerate(l)); res=0
 for i,x in enumerate(b):
  y=x-k
  if y<0 or y in b: continue
  bb=sorted(b[:i]+b[i+1:]+(y,),reverse=True)
  nu=tuple(z for j,t in enumerate(bb) if (z:=t-len(l)+j+1)>0)
  res+=(-1)**sum(y<z<x for z in b)*char(nu,tuple(rest))
 return res
def code(r):
 z=0
 for v in reversed(r): z=(z<<v)+(1<<(v-1))
 return z
def cut(r): return tuple(k for k in r if k>1)
def square(r):
 return tuple(sorted(sum(((k,) if k%2 else (k//2,k//2) for k in r),()),reverse=True))
def class_size(r):
 return factorial(sum(r))//prod(i**k*factorial(k) for i,k in Counter(r).items())
def audit(l,mu):
 n=sum(l);assert sum(mu)==n
 out=[]; norms=[0,0,0];pair=[0,0]
 for r in parts(n,n):
  x=char(l,r);x2=char(l,square(r));y=char(mu,r); w=class_size(r);p=x*x+x2;s=x*x-x2
  vals=(w*x*x,w*p*p,w*s*s)
  for j,a in enumerate(vals): norms[j]+=a
  pair[0]+=w*p*y;pair[1]+=w*s*y
  out.append([r,x,*vals])
 den=2*factorial(n)
 assert all(a%den==0 for a in pair) and norms[0]==factorial(n)
 return out,norms,[a//den for a in pair]
if __name__=='__main__':
 here=Path(sys.argv[1]) if len(sys.argv)>1 else Path('formalization/KiwiLean/S0047')
 l=(8,6,4,3,2,2,1,1);mu=(2,)*13+(1,)
 out,norms,g=audit(l,mu)
 f=(here/'FiniteAtlas27Data.lean').read_text()
 xs={int(a):int(b) for a,b in re.findall(r'\((\d+),(-?\d+)\)',f.split('def X (')[1].split('def U ')[0])}
 assert all(x==xs.get(code(cut(r)),0) for r,x,*_ in out)
 print('n=27 classes:',len(out),'support:',sum(x!=0 for r,x,*_ in out),'multiplicities:',g,'norms:',norms)
 u= re.search(r'def U [^\n]*? then (\d+) else (\d+)',f)
 assert norms[1:]==[int(u[1]),int(u[2])]
 t,nn,gg=audit((8,6,4,2,1),(3,)*7)
 print('n=21 classes:',len(t),'multiplicities:',gg)
 assert gg[0]*2*factorial(21)==195473944748960317440000 and gg[1]*2*factorial(21)==197006673014111600640000
 # Independent character of the two-column edge: sign times the difference of the
 # permutation characters on 13- and 12-element subsets. A subset fixed by a cycle
 # type is a union of cycles, so the two traces are consecutive polynomial coefficients.
 for r,x,*_ in out:
  f=[1]+[0]*13
  for k in r:
   for j in range(13,k-1,-1): f[j]+=f[j-k]
  assert char(mu,r)==(-1)**(27-len(r))*(f[13]-f[12])
 print('Every edge character agrees with the independent fixed-subset calculation.')
