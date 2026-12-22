import pickle
from mpmath import mp,mpf
mp.dps=40
q={k:mpf(v) for k,v in pickle.load(open('q70.pkl','rb')).items()}
def F(n,d,k): return mpf(0) if k<=0 or k>=n else mpf(1) if d<=0 else (mpf(0) if d>n-2 else q[n,d,k])
def V(n,m,k): return mpf(1)/mp.binomial(n,k) if m==1 else (F(n,m-2,k)-F(n,m,k))/2
cr=[];vb=[];tot=0
for n in range(6,71):
  for d in range(1,n-3):
    for k in range(2,n//2+1):
      a=[F(n,d+2,k+i) for i in (-1,0,1)]; b=[2*V(n,d+2,k+i) for i in (-1,0,1)]
      tot+=1
      c=2*a[1]*b[1]-a[0]*b[2]-a[2]*b[0]
      if c<0: cr.append((n,d,k))
      if b[1]**2<b[0]*b[2]: vb.append((n,d,k))
print(tot,len(cr),len(vb))
import collections
# characterize: for cross failures, n-d and k
c2=collections.Counter((n-d) for n,d,k in cr); print(sorted(c2.items())[:30])
print([x for x in cr if x[0]==30])
