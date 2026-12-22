import pickle
from mpmath import mp,mpf
mp.dps=40
q={k:mpf(v) for k,v in pickle.load(open('q70.pkl','rb')).items()}
def F(n,d,k): return mpf(0) if k<=0 or k>=n else mpf(1) if d<=0 else (mpf(0) if d>n-2 else q[n,d,k])
def V(n,m,k): return mpf(1)/mp.binomial(n,k) if m==1 else (F(n,m-2,k)-F(n,m,k))/2
unc=[];unc2=[]
for n in range(6,71):
  for k in range(2,n//2+1):
    v={m:[V(n,m,k+i) for i in (-1,0,1)] for m in range(1,n+1)}
    conv={m:v[m][0]+v[m][2]>2*v[m][1] for m in v}
    lc={m:v[m][1]**2>=v[m][0]*v[m][2] for m in v}
    def cross(d):
        a=[F(n,d+2,k+i) for i in (-1,0,1)]; b=[2*x for x in v[d+2]]
        return 2*a[1]*b[1]>=a[0]*b[2]+a[2]*b[0]
    def pair(m,mm):
        a,b=v[m],v[mm]; return 2*a[1]*b[1]>=a[0]*b[2]+a[2]*b[0]
    for d in range(1,n-3):
        H=all(conv[m] for m in range(d,0,-2))
        T=all(lc[dd+2] and cross(dd) for dd in range(d,n-1,2))
        T2=all(lc[m] for m in range(d+2,n+1,2)) and all(pair(m,mm) for m in range(d+2,n+1,2) for mm in range(m+2,n+1,2))
        if not(H or T): unc.append((n,d,k))
        if not(H or T2): unc2.append((n,d,k))
print('uncovered (q-cross):',len(unc),unc[:30]);print('uncovered (pairwise):',len(unc2),unc2[:20])
