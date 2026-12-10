from random import Random
from math import cos,pi,fsum
r=Random(419169)
tests=0
for m in range(13):
 for K in range(2*m+1,2*m+8):
  for _ in range(30):
   F=sorted([r.randrange(1,100) for _ in range(m+1)],reverse=True)
   G=sorted([r.randrange(1,100) for _ in range(m+1)],reverse=True)
   for z in range(m+1):
    exact=sum(F[abs(u)]*G[abs(v)]*(1 if u+v==z else -1)
              for u in range(-m,m+1) for v in range(-m,m+1) if (u+v-z)%K==0)
    assert exact>=F[z]*G[0]
    tests+=1
trig=0
for k in range(1,48):
 c=[0.0 if (4*x)%k==0 and (4*x//k)%2 else cos(2*pi*x/k) for x in range(k)]
 for a in range(1,17,2):
  for b in range(1,17,2):
   for j in range(k):
    val=fsum(x**a*c[(j-i)%k]**b for i,x in enumerate(c))
    if c[j]:
      assert c[j]*val>0,(k,a,b,j,val)
    else:
      assert abs(val)<1e-12
    trig+=1
print(tests,'exact antiperiodic weight checks;',trig,'trigonometric checks passed.')
