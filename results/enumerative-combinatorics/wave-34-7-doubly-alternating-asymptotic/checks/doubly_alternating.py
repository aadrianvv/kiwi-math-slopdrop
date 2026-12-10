from math import comb,pi,factorial
from fractions import Fraction as F
from itertools import permutations
E=[1]
for n in range(1,102):
 E.append(1 if n==1 else sum(comb(n-1,k)*E[k]*E[n-1-k] for k in range(0,n,2)))
def exact(n):
 J=n//2
 y=[F(1)]+[F(0)]*J
 U=[F(1,2*k+1) for k in range(J+1)]
 Pu=[y]
 for m in range(1,n+1):
  Pu.append([sum(Pu[-1][i]*U[j-i] for i in range(j+1)) for j in range(J+1)])
 delta=int(n%2==0)
 H=[F(comb(2*k,k),4**k) if delta else F(k==0) for k in range(J+1)]
 p=lambda m:F(E[m]**2,factorial(m))
 g=sum(p(n-2*j)*sum(Pu[n-2*j][i]*H[j-i] for i in range(j+1)) for j in range(J+1))
 assert g.denominator==1
 return g,p(n)
def alt(p):
 return all((p[i]>p[i+1])==(i%2==0) for i in range(len(p)-1))
for n in range(1,9):
 truth=0
 for p in permutations(range(n)):
  if alt(p):
   q=[0]*n
   for i,x in enumerate(p):q[x]=i
   truth+=alt(q)
 assert exact(n)[0]==truth
print('Direct permutation counts agree through n=8.')
for n in (30,31,60,61,100,101):
 g,p=exact(n)
 l=4/pi**2;delta=int(n%2==0)
 pred=1+l**-2/(3*n)+(l**-2*(delta/2-1/3)+l**-4/18)/n**2
 print(n,float(g/p),pred,n**3*(float(g/p)-pred))
