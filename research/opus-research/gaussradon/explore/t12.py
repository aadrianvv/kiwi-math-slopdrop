import pickle,sys
from mpmath import mp,mpf
mp.dps=40
q={k:mpf(v) for k,v in pickle.load(open('q70.pkl','rb')).items()}
def F(n,d,k): return mpf(0) if k in(0,n) else mpf(1) if d<=0 else (mpf(0) if d>n-2 else q[n,d,k])
def tab(n):
    V={}
    for k in range(1,n):
        V[1,k]=mpf(1)/mp.binomial(n,k)
        for m in range(2,n+1): V[m,k]=(F(n,m-2,k)-F(n,m,k))/2
    return V
eps=mpf(10)**-22
for n in (8,12,16,21,30,40,55,70):
    V=tab(n); tp=0;tpt=0; pat=0; t2=0;t2t=0; lcpat=0; ex=[];ex2=[]; both=[]
    for par in (0,1):
      ms=[m for m in range(1,n+1) if m%2==par]
      # TP2 for k<n/2 : V[m2,k+1]V[m,k]>=V[m,k+1]V[m2,k]
      for k in range(1,n//2):
        if 2*k+1>n: continue
        for m in ms[:-1]:
          tpt+=1
          if V[m+2,k+1]*V[m,k]<V[m,k+1]*V[m+2,k]*(1-eps): tp+=1;ex.append((m,k))
      for k in range(2,n//2+1):
        conv=[V[m,k-1]+V[m,k+1]-2*V[m,k]>0 for m in ms]
        lc=[V[m,k]**2>=V[m,k-1]*V[m,k+1] for m in ms]
        # first nonconvex index
        i0=next((i for i,c in enumerate(conv) if not c),len(ms))
        l0=next((i for i,c in enumerate(lc) if c),len(ms))
        if not all(lc[l0:]): lcpat+=1
        if i0<l0: pat+=1
        # T2 on i,j>=i0
        M=ms[i0:]
        for x in range(len(M)):
          for y in range(len(M)):
            s=x+y; t2t+=1
            if V[M[x],k-1]*V[M[y],k+1]>V[M[s//2],k]*V[M[(s+1)//2],k]*(1+eps): t2+=1; ex2.append((M[x],M[y],k,ms[i0]))
    print(n,'TP2 bad',tp,tpt,ex[:3],'| lc not upward closed',lcpat,'| nonconvex before LC',pat,'| T2 bad',t2,t2t,ex2[:6],flush=True)
