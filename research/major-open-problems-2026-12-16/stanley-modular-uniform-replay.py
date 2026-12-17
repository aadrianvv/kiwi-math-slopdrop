from itertools import combinations, product
from math import comb
from fractions import Fraction
from collections import Counter
import sympy as s
def rank(V,p):
 U=[list(v) for v in V];h=0
 if not U:return 0
 for j in range(len(U[0])):
  k=next((k for k in range(h,len(U)) if U[k][j]%p),None)
  if k is None:continue
  U[h],U[k]=U[k],U[h];c=pow(U[h][j],-1,p)
  U[h]=[(c*a)%p for a in U[h]]
  for k in range(h+1,len(U)):
   if U[k][j]%p:U[k]=[(a-U[k][j]*b)%p for a,b in zip(U[k],U[h])]
  h+=1
  if h==len(U):break
 return h
def hvec(V,p,r):
 f=[0]*(r+1)
 for d in range(r+1):
  f[d]=sum(rank(C,p)==d for C in combinations(V,d))
 return tuple(sum(f[i]*(-1)**(j-i)*comb(r-i,j-i) for i in range(j+1)) for j in range(r+1))
def example(p=5):
 H=[(1,u,0,0,0,0) for u in range(p)]+[(0,1,0,0,0,0)]
 bases=[[(int(t==i),int(t==i+1),1,t,0,0) for t in range(4)] for i in [2,0]]
 b0,b1=bases
 b1=[b[:2]+(0,0)+b[2:4] for b in b1]
 def products(I,M):
  x,y=M
  return s.prod(x+i*y for i in I)
 xs=s.symbols('a b c d')
 def exps(deg):return [(deg-i,i) for i in range(deg+1)]
 def coeff(poly,C):
  P=s.Poly(poly,*xs,domain='QQ')
  return [P.coeff_monomial(t) for t in C]
 def forms(deg):
  d,e=deg
  C=[a+b for a in exps(d) for b in exps(e)]
  left=[products(I,xs[:2]) for I in combinations(range(4),d)] if d>2 else [xs[0]**a*xs[1]**b for a,b in exps(d)]
  right=[products(I,xs[2:]) for I in combinations(range(4),e)] if e>2 else [xs[2]**a*xs[3]**b for a,b in exps(e)]
  il=[list(I) for I in combinations(b0,d)] if d>2 else [[] for f in left]
  ir=[list(I) for I in combinations(b1,e)] if e>2 else [[] for f in right]
  rows=[coeff(f*g,C) for (f,A),(g,B) in product(zip(left,il),zip(right,ir)) if rank(A+B,p)==len(A+B)]
  if not rows:return set()
  _,piv=s.Matrix(rows).rref()
  assert len(piv)==len(rows)
  return {C[i] for i in piv}
 I=set()
 for d,e in product(range(5),repeat=2):I|=forms((d,e))
 for x in I:
  for i,t in enumerate(x):
   if t:
    y=tuple(t-(i==j) for j,t in enumerate(x))
    assert y in I
 Hs={0:hvec(H,p,2),1:(1,p-1),2:(1,)}
 out=Counter()
 for a in I:
  j=sum(a);e=max(0,sum(a[:2])-2)+max(0,sum(a[2:])-2)
  for k,c in enumerate(Hs[e]):out[j+k]+=c
 expected=hvec(H+b0+b1,p,6)
 assert tuple(out[i] for i in range(7))==expected,(out,expected)
 print('PASS two uniform quotient factors over GF(5), independent rank and leading-term polynomials:',expected)
example()
