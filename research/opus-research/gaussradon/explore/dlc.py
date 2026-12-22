import pickle
from mpmath import mp,mpf
mp.dps=40
q={k:mpf(v) for k,v in pickle.load(open('q70.pkl','rb')).items()}
def F(n,d,k): return mpf(0) if k in(0,n) else mpf(1) if d<=0 else (mpf(0) if d>n-2 else q[n,d,k])
bad=0;tot=0;badC=[];mx=[]
for n in range(5,71):
  for d in range(1,n-1):
    D=[F(n,d,k+1)-F(n,d,k) for k in range(0,(n+1)//2)]   # D_k, k<= (n-1)/2
    D=[x for x in D]
    if min(D)<0 and abs(min(D))>1e-30: print('neg',n,d)
    Kmax=(n-1)//2 - (1 if n%2==1 and False else 0)
    prev=None
    for k in range(1,Kmax+1):
        if D[k]<mpf(10)**-28 : break
        R=D[k]/D[k-1]
        if prev is not None:
            tot+=1
            if R>prev*(1+mpf(10)**-12):
                bad+=1
                mx.append((float(R),n,d,k))
                if R>1: badC.append((n,d,k,float(R),float(prev)))
        prev=R if prev is None else R
print(tot,bad,len(badC),badC[:10],max(mx)[:4], sorted(mx)[-5:])
