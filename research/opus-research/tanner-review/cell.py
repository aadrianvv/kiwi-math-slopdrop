# direct numerical test of the Cell Theorem (own code): sup over plane distance b and triangle of int g_b  vs 6 Phi0
import numpy as np
from scipy.optimize import minimize
from geo import anti,PI
def par(be):
    d=PI/3-be; s,C=np.sin(be),np.cos(be); k=2*d/(d+s*C); q=1-k*s*s/3
    K=k*(1+C*C/2); c=3**.5*q*s/np.sqrt(2+C*C); return K,c,1-K/3-c,C/np.sqrt(2+C*C)
def cellint(b,T,K,lam):
    """T:(N,3,2) triangle in gnomonic chart from u (tan phi coords); returns int_Delta (lam-G_b)"""
    tc=T.mean(1); A=S=V=0
    for k in range(3):
        p,q=T[:,k],T[:,(k+1)%3]; e=q-p; e=e/np.linalg.norm(e,axis=1)[:,None]
        t1=(p*e).sum(1); t2=(q*e).sum(1); f=p-t1[:,None]*e; h=np.linalg.norm(f,axis=1)+1e-300
        side=np.sign((f*(f-tc)).sum(1)); a1,a2=np.arctan2(t1,h),np.arctan2(t2,h)
        s1,v1=anti(a1,h,b); s2,v2=anti(a2,h,b); o1,_=anti(a1,h,np.ones_like(b)); o2,_=anti(a2,h,np.ones_like(b))
        S=S+side*(s2-s1); V=V+side*(v2-v1); A=A+side*(o2-o1)
    return lam*A-(S-K*V)
if __name__=="__main__":
    rng=np.random.default_rng(3)
    ang=np.array([0,2*PI/3,4*PI/3]); Reg=np.stack([np.cos(ang),np.sin(ang)],1)*2*2**.5
    for be in [.01,.05,.15,.3,.45,.6,.75,.9,1.0,1.03,1.045]:
        K,c,lam,b0=par(be); ref=cellint(np.array([b0]),Reg[None],K,lam)[0]; w=-9
        for _ in range(4):
            N=100000; b=rng.uniform(0.02,1,N); T=(rng.normal(size=(N,3,2))+rng.normal(size=(N,1,2))*.5)*np.exp(rng.uniform(-1,3,(N,1,1)))
            f=cellint(b,T,K,lam); i=np.argsort(-f)[:4]
            for j in i[:3]:
                x=np.r_[b[j],T[j].ravel()]
                fn=lambda x:9. if not .001<x[0]<1 else -cellint(x[:1],x[1:].reshape(1,3,2),K,lam)[0]
                for _ in range(3): r=minimize(fn,x,method="Nelder-Mead",options=dict(maxfev=3000,maxiter=3000,xatol=1e-10,fatol=1e-14,adaptive=True)); x=r.x
                if -r.fun>w: w=-r.fun; bx=x
        R=np.linalg.norm(bx[1:].reshape(3,2),axis=1)
        print("beta0=%.3f kappa=%.3f lam=%+.4f b0=%.4f 6Phi0=%.8f  sup-6Phi0=%.1e at b=%.4f, vertex tan(phi)="%(be,K,lam,b0,ref,w-ref,bx[0]),np.round(R,3),flush=True)
