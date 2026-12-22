import sympy as s
from math import comb,gcd
from functools import reduce
x,z=s.symbols('x z')
a= s.Poly(sum(c*x**i for i,c in enumerate([1,6,13,-12,-14,8,4,-2])),x)
d=s.Poly(sum(c*x**i for i,c in enumerate([8,36,64,-24,-80,4,32,0,-4])),x)
K=(d-a).exquo(s.Poly(1+x,x)); T=K*K-a-d; Q=(T*T-4*a*d).exquo(s.Poly(2-x,x))
for P,intervals,expect in [(K,[(-2,-1,1),(-1,0,1),(0,1,1),(1,2,1)],[8,7,7,5]),(T,[(-4,-3,2),(-3,-2,2),(-1,0,1),(0,1,1),(1,2,1)],[930304,930304,40,40,8]),(Q,[(-2,-1,1),(-1,0,1),(0,1,1),(1,2,1)],[11760,784,784,3600])]:
 n=P.degree(); got=[]
 for a0,b0,q in intervals:
  p=[(b0-a0)**j*sum(int(P.nth(r))*comb(r,j)*a0**(r-j)*q**(n-r) for r in range(j,n+1)) for j in range(n+1)]
  got.append(min(sum(p[j]*comb(n-j,i-j) for j in range(i+1)) for i in range(n+1)))
 assert got==expect,(got,expect)
 print(n,got)
P=[-1,2,-2,2,-2,2,0,0,0,-2,0,2,-2]; count=0
while len(P)>1:
 c,b=P[0],P[-1]; print(len(P)-1,c,b)
 assert abs(b)!=abs(c)
 if abs(b)>abs(c): P=[b*u-c*v for u,v in zip(P,P[::-1])][1:]; count+=1
 else: P=[c*u-b*v for u,v in zip(P,P[::-1])][:-1]
 while P[-1]==0:P.pop()
 g=reduce(gcd,P);P=[u//g for u in P]
assert count==8
print('count',count)
