import numpy as np, time
from scipy.optimize import minimize
from geo import *
rng=np.random.default_rng(7)
vlo,vhi=reg(np.array([1/3]))[1][0],reg(np.array([1/3**.5]))[1][0]
print("v range where caps overlap",vlo,vhi)
def fam(kind,N):
    if kind=="gauss": P=rng.normal(size=(N,4,3))*np.exp(rng.uniform(-.5,1.5,(N,1,1)))+rng.normal(size=(N,1,3))*rng.uniform(0,.8,(N,1,1))
    if kind=="near": 
        P=REG[None]*3*rng.uniform(1/3,.6,(N,1,1))+rng.normal(size=(N,4,3))*10**rng.uniform(-3,0,(N,1,1))
    if kind=="planes":   # random planes, distances b_i of any sign
        n=rng.normal(size=(N,4,3)); n/=np.linalg.norm(n,axis=2)[:,:,None]; b=rng.uniform(-.3,1.1,(N,4))
        P=np.stack([np.linalg.solve(np.delete(n,i,1)+0,np.delete(b,i,1)[:,:,None])[:,:,0] for i in range(4)],1)
        P=P[np.abs(P).max((1,2))<1e4]
    if kind=="flat":
        P=rng.normal(size=(N,4,3))*np.exp(rng.uniform(0,2.5,(N,1,1))); P[:,:,2]*=10**rng.uniform(-2.,0,(N,1)); P+=rng.normal(size=(N,1,3))*.2
    if kind=="outside":  # one facet plane through / beyond 0
        P=rng.normal(size=(N,4,3))*np.exp(rng.uniform(0,2.,(N,1,1))); P[:,:3,2]=rng.uniform(0,.15,(N,1)); P[:,3,2]=np.abs(P[:,3,2])+.2
    return P
for k in ["gauss","near","planes","flat","outside"]:
    best=9;tot=0;ntr=0;bad=0
    for _ in range(20):
        P=fam(k,50000); s,v=sv(P); ok=np.isfinite(s)&np.isfinite(v)&(v>vlo)&(v<vhi); P=P[ok]
        if len(P)==0: continue
        g=s[ok]-sreg_of_v(v[ok],45)[0]; tot+=len(g); bad+=(g<-1e-9).sum(); i=g.argmin()
        if g[i]<best: best=g[i];bp=P[i]
    print(k,"tested in overlap range",tot,"violations",bad,"min gap",best,flush=True)
# local minimisation of the gap from random starts at prescribed v
def obj(x,vt):
    P=x.reshape(1,4,3); s,v=sv(P)
    if not np.isfinite(s[0]+v[0]): return 50.
    return s[0]+40*(v[0]-vt)**2*10+0
def dist(P):
    G=np.linalg.norm(P,axis=1); D=[np.linalg.norm(P[i]-P[j]) for i in range(4) for j in range(i)]
    return max(np.ptp(D),np.ptp(G))
for frac in [.02,.1,.3,.5,.7,.9,.98]:
    vt=vlo+frac*(vhi-vlo); st,bt=sreg_of_v(np.array([vt])); out=[]
    for t in range(14):
        x0=(rng.normal(size=(4,3))*1.8+(rng.normal(size=3)*.6 if t%2 else 0)).ravel()
        r=None
        for _ in range(4):
            r=minimize(obj,x0,args=(vt,),method="Nelder-Mead",options=dict(maxfev=2500,maxiter=2500,xatol=1e-9,fatol=1e-13,adaptive=True)); x0=r.x
        s,v=sv(x0.reshape(1,4,3)); g=s[0]-sreg_of_v(v)[0][0]; out.append((g,dist(x0.reshape(4,3))))
    out.sort(); print("v=%.4f b0=%.4f s_reg=%.4f"%(vt,bt[0],st[0]),"best gaps:",["%.2e/%.0e"%o for o in out[:4]],"worst %.3f"%out[-1][0],flush=True)
