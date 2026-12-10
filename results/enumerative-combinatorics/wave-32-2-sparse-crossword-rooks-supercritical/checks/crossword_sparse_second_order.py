"""Enumerate the two-defect component weight; independent small crossword/ASM checks."""
from fractions import Fraction
from itertools import combinations, product
from functools import lru_cache
from math import factorial, comb

def connected(M):
 n=len(M)
 A=[set() for _ in range(2*n)]
 for i in range(n):
  for j in range(n):
   if M[i][j]:
    A[i].add(n+j)
    A[n+j].add(i)
 S={0}; Q=[0]
 while Q:
  for a in A[Q.pop()]-S:
   S.add(a);Q.append(a)
 return len(S)==2*n

def asms(n,k):
 rows=[]
 for q in range(0,min(k,(n-1)//2)+1):
  for I in combinations(range(n),2*q+1):
   row=[0]*n
   for i,j in enumerate(I):row[j]=(-1)**i
   rows.append((tuple(row),q))
 def step(M,C,r):
  if len(M)==n:
   if r==0 and C==(1,)*n:yield M
   return
  for x,q in rows:
   if q>r:continue
   D=tuple(a+b for a,b in zip(C,x))
   if all(0<=a<=1 for a in D):
    yield from step((*M,x),D,r-q)
 yield from step((),(0,)*n,k)

def triangles(n,k):
 """Independent reverse enumeration by interlacing positions of column sums."""
 def preceding(I):
  return (J for J in product(*(range(a,b+1) for a,b in zip(I,I[1:])))
          if all(a<b for a,b in zip(J,J[1:])))
 def walk(I,r,rev):
  if not I:
   if not r:yield tuple(reversed(rev))
   return
  X=set(I)
  for J in preceding(I):
   Y=set(J)
   q=len(Y-X)
   if q<=r:yield from walk(J,r-q,(*rev,tuple((i in X)-(i in Y) for i in range(n))))
 yield from walk(tuple(range(n)),k,())

def count_rooks(n,black):
 H={};V={}
 for axis,A in enumerate((H,V)):
  idx=0
  for i in range(n):
   run=False
   for j in range(n):
    v=(i,j) if axis==0 else (j,i)
    if v in black:
     run=False;continue
    if not run:
     idx+=1;run=True
    A[v]=idx-1
 a=max(H.values(),default=-1)+1;b=max(V.values(),default=-1)+1
 if a!=b:return 0
 adj=[0 for _ in range(a)]
 for v,h in H.items():adj[h]|=1<<V[v]
 adj.sort(key=int.bit_count)
 @lru_cache(None)
 def rec(i,left):
  if i==a:return 1
  t=left&adj[i]; out=0
  while t:
   x=t&-t;t^=x
   out+=rec(i+1,left^x)
  return out
 return rec(0,(1<<a)-1)

def words_clean(n,B):
 return all(0<i<n-1 and 0<j<n-1 and
            not any((i+x,j+y) in B for x,y in [(1,0),(-1,0),(0,1),(0,-1)])
            for i,j in B)

def main():
 a=sum(connected(M) for M in asms(3,1));b=sum(connected(M) for M in asms(5,2))
 assert (a,b)==(1,44)
 g=Fraction(b,factorial(5)**2)/Fraction(a,factorial(3)**2)**2
 assert g==Fraction(99,25) and g-Fraction(9,2)==Fraction(-27,50)
 print('Connected clean counts:',a,b,'pair activity:',g)
 M = [sum(connected(M) for M in f(7,3)) for f in (asms,triangles)]
 assert M==[13140,13140],M
 eta=Fraction(M[0]*36**3,factorial(7)**2)
 cubic=3*g+eta-2*g**2-Fraction(9,2)
 assert eta==Fraction(5913,245) and cubic==Fraction(9279,61250)
 print('Independent 7x7 connected triple counts:',M,'triple activity:',eta,'cubic coefficient:',cubic)
 checks=0
 for n in range(2,7):
  for h in range(3):
   ac=0;r=0
   for I in combinations(product(range(n),repeat=2),h):
    B=set(I)
    if words_clean(n,B):r+=count_rooks(n,B)
    checks+=1
   ac=sum(1 for _ in asms(n,h))
   assert r==ac,(n,h,r,ac)
 print('Verified crossword/ASM aggregate identity:',checks,'grids')
if __name__=='__main__':main()

if __name__=='__main__':
    import sympy as sp
    x=sp.symbols('x')
    gamma=sp.Rational(99,25);eta=sp.Rational(5913,245)
    A,B,C=sp.symbols('A B C')
    z=x+A*x**2+B*x**3+C*x**4
    trunc=lambda u:sp.series(u,x,0,4).removeO().expand()
    pol=sp.Poly(trunc((1-2*x)*(z+2*gamma*z**2+3*eta*z**3)-x*(1+z+gamma*z**2+eta*z**3)),x)
    sol=sp.solve(pol.all_coeffs(),(A,B),dict=True)[0]
    z=(x+A*x**2+B*x**3).subs(sol)
    U=trunc((1-2*x)/(1+z+gamma*z**2+eta*z**3))
    F=trunc(-x*sp.log(z/x)-3*x-(1-2*x)*sp.log(U))
    assert F==-sp.Rational(27,50)*x**2+sp.Rational(9279,61250)*x**3,F
    print('Independent series expansion of the linear-density rate:',F)

if __name__=='__main__':
    expected=[5,17,5,16,5,16,28,34]
    counts=[]
    for h,l,m in product(range(2),repeat=3):
        n=h+l+m+4;a=l+1;b=a+m+1
        p=[a]+list(range(n-2,b,-1))+[0]+list(range(a+1,b))+[n-1]+list(range(a-1,0,-1))+[b]
        counts.append(count_rooks(n,set(enumerate(p))))
    assert counts==expected
    print('Extreme-minimal skew-merged obstruction template counts:',counts)
