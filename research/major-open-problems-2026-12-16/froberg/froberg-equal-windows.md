# Equal-degree Fröberg, five variables and seven forms: windows replay

Finite degree ledger. For each d the two printed triples (e₀,a-bound,b-bound) refer to T−1 and T respectively. R is extended by zero outside the socle range. All degree arithmetic uses integers. Run this standalone block under Python 3.10+ with assertions enabled. See froberg-equal-full.md.

```python
from math import comb
def f(t):return comb(t+4,4) if t>=0 else 0
def c(e,t):return sum((-1)**i*comb(4,i)*f(t-i*e) for i in range(5))
def h(d,t):return f(t)-7*f(t-d)+21*f(t-2*d)
def T(d):return next(t for t in range(2*d,3*d+1) if h(d,t)<=0)

from functools import lru_cache
@lru_cache(None)
def R(q,t,n=5):
 return sum((-1)**i*comb(n,i)*comb(t-q*i+n-1,n-1)for i in range(n+1)if t>=q*i)
big=10**9
A={5:(24,[(25,23,1000),(26,22,1900)]),6:(30,[(30,29,386),(31,28,2219)]),7:(35,[(35,34,1442),(36,33,4305)]),8:(40,[(41,39,3394),(42,38,7594)])}
B={5:(25,[(26,24,850),(27,23,2250)]),6:(30,[(31,30,161),(32,29,2490)]),7:(36,[(37,35,1771),(38,34,5572)]),8:(42,[(43,41,5081)])}
S={5:(1,[(2,0,858)]),8:(3,[(4,2,196)]),9:(4,[(4,3,122),(5,2,427)]),11:(5,[(6,4,273)]),14:(7,[(7,6,280),(8,5,1036)])}
O=[(5,9),(6,11),(8,15),(10,19),(14,26)]
def losses(q,t,n,cases,isB=False):
 j0,pairs=cases
 if isB:
  if t>=(j0+len(pairs)+1)*q:return big
 else:
  if t<=(j0-len(pairs)-1)*q+n*(q-1):return big
 return sum(v*max(0,(R(q,t-k*q,n)-R(q,t-j*q,n))*(-1 if isB else 1))for j,k,v in pairs)
def BL(e,q,t):
 b=losses(q,t,5,B[e],True)
 if e==7 and 2*t<=78*q-5 and (t<38*q or (q,t) in [(3,114),(5,192)]):b=0
 if e==5 and (q,t)==(5,136):b=850*(R(5,6)-R(5,16))+1234*R(5,1)
 return b
def ko(H,k,b):
 for a in range(H,b):
  if k+1<(a//2-2)+(1+3*(a%2)):return False
  k+=1
  if a+1<b:
   if k+1<(a//2-2)+(2+3*(a%2)):return False
   k+=1
 return True
def result(d,x,e,S=S,O=O):
 t=T(d)-x;q,r=divmod(d,2*e);D=d-r
 a=losses(q,t-3*r,5,A[e])
 b=BL(e,q,t-2*r)
 logs=[]
 for j in range(1,r+1):
  g=D+j;k=t-3*(r-j)-2*g;u=t-2*(r-j)-g
  sw=[]
  for H in S:
   p=(g-1)//H
   start=H*p;kk=k-(2*(g-start)-1)
   if start>=D-1 and ((H+1)//2)*p>=D//2 and ko(start,kk,g):
    sw.append((losses(p,kk,4,S[H]),H,p,kk))
  v=min(sw,default=(big,None,None,None))
  a+=v[0]
  aux=[(H,(g-1)//H)for H,Z in O if ((H+1)//2)*((g-1)//H)>=D//2 and u<=Z*((g-1)//H)-2]
  if not aux:b=big
  logs.append((v,aux[:1]))
 return a,b,logs
def works(d,x,e,S=S,O=O):
 a,b,_=result(d,x,e,S,O);z=h(d,T(d)-x)
 return a<=max(0,z) and b<=max(0,-z)

for d in range(5,154):
 t=T(d)
 assert all(h(d,u)>0 for u in range(t)) and h(d,t)<=0
 assert t<6*(d//2)+2*(d%2) and t<3*d
for d in range(28,154):
 print(d,end=': ')
 for x in (1,0):
  t=T(d)-x
  e=next(e for e in (7,5,6,8) if works(d,x,e))
  q,r=divmod(d,2*e)
  D=d-r
  assert q>0 and t-3*r>=4*e*q-4 and t-2*r<6*e*q
  a,b,log=result(d,x,e)
  assert a<=max(0,h(d,t)) and b<=max(0,-h(d,t))
  print((e,a,b),end=' ')
 print()
print('all windows OK')
```
