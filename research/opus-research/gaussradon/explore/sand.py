import pickle
from mpmath import mp,mpf
mp.dps=40
q={k:mpf(v) for k,v in pickle.load(open('q70.pkl','rb')).items()}
def F(n,d,k): return mpf(0) if k<=0 or k>=n else mpf(1) if d<=0 else (mpf(0) if d>n-2 else q[n,d,k])
def V(n,m,k): return mpf(1)/mp.binomial(n,k) if m==1 else (F(n,m-2,k)-F(n,m,k))/2
L=lambda x:x[0]*x[2]/x[1]**2
lo=hi=tot=0;mono=0;monot=0;exl=[];exh=[]
for n in range(6,71):
  for k in range(2,n//2+1):
    lv={m:L([V(n,m,k+i) for i in (-1,0,1)]) for m in range(2,n+1)}
    for m in range(2,n-1):
        monot+=1
        if lv[m+2]>lv[m]: mono+=1
    for d in range(1,n-2):
        lq=L([F(n,d,k+i) for i in (-1,0,1)])
        tot+=1
        if lq<lv[d+2]*(1-mpf(10)**-20): lo+=1; exl.append((n,d,k))
        if d>=2 and lq>lv[d]*(1+mpf(10)**-20) and lv[d]<1: hi+=1; exh.append((n,d,k,float(lq),float(lv[d])))
print('tot',tot,'Lam(q(d))<Lam(v_{d+1}):',lo,exl[:8]);print('Lam(q(d))>Lam(v_{d-1}) with v_{d-1} LC:',hi,exh[:8]);print('Lam(v_m) not decreasing in m (step2):',mono,monot)
