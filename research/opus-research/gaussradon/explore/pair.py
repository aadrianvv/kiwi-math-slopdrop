import pickle
from mpmath import mp,mpf
mp.dps=40
q={k:mpf(v) for k,v in pickle.load(open('q70.pkl','rb')).items()}
def F(n,d,k): return mpf(0) if k<=0 or k>=n else mpf(1) if d<=0 else (mpf(0) if d>n-2 else q[n,d,k])
def V(n,m,k): return mpf(1)/mp.binomial(n,k) if m==1 else (F(n,m-2,k)-F(n,m,k))/2
for n in (8,10,13,16,20,25,30,40,50,60,70):
    bad=[];tot=0;lcb=[]
    for k in range(2,n//2+1):
        for m in range(1,n+1):
            if V(n,m,k)**2<V(n,m,k-1)*V(n,m,k+1): lcb.append((m,k))
            for mp_ in range(m+2,n+1,2):
                tot+=1
                a=[V(n,m,k+i) for i in (-1,0,1)]; b=[V(n,mp_,k+i) for i in (-1,0,1)]
                if 2*a[1]*b[1]<a[0]*b[2]+a[2]*b[0]: bad.append((m,mp_,k))
    # minimal m such that all pairs with both >= m are ok, per k
    thr={}
    for k in range(2,n//2+1):
        bm=[max(x[0],1) for x in bad if x[2]==k]; lm=[x[0] for x in lcb if x[1]==k]
        thr[k]=(max(bm)+1 if bm else 1, max(lm)+1 if lm else 1)
    print(n,len(bad),tot,'k:(pair-ok-from m, LC-from m)',thr,flush=True)
