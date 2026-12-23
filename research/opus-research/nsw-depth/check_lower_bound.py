"""Floating-point sanity check of Theorem 1 through its two-dimensional marginal: phi(t,w)=exp(-max of affine)
on (0,oo)xR (truncated grid), P ~ t^(a-1) phi, tilt exp(-lam t) with lam*E_Q[T]=1-a, z0=E_Q(T,W), and the mass of
{w0 t - t0 w <= 0} and its complement compared with kappa(a). Random search + hill climbing for small values."""
import numpy as np, math, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
kappa=lambda a:(a/math.e)**a/math.gamma(a)
n=260
u=(np.arange(n)+.5)/n
# t-grid: log-spaced to resolve t^(a-1) near 0
lt=np.linspace(-14,2.5,n); t=np.exp(lt); dt=t*(lt[1]-lt[0])
w=np.linspace(-6,6,n); W=w[None,:]; T=t[:,None]
def val(par,a):
    A,B,C=par
    psi=np.max(A[:,None,None]*T+B[:,None,None]*W+C[:,None,None],axis=0)
    psi=psi+np.where((T>math.exp(2.5)),1e9,0); psi-=psi.min()
    phi=np.exp(-psi)
    base=phi*dt[:,None]                       # phi dt dw
    L=base.sum(1)
    f=lambda lam:lam*(L*np.exp(-lam*t)*t).sum()/(L*np.exp(-lam*t)).sum()
    lo,hi=1e-6,1e6
    for _ in range(80):
        m=math.sqrt(lo*hi)
        if f(m)<1-a: lo=m
        else: hi=m
    lam=lo; q=base*np.exp(-lam*T); q/=q.sum()
    t0=(q*T).sum(); w0=(q*W).sum()
    p=base*T**(a-1); p/=p.sum()
    s=(p[(t0*W-w0*T)>=0]).sum()
    return min(s,1-s)
worst={}
for a in (.2,.5,.8,1.0):
    best=9
    for r in range(12):
        k=rng.integers(2,6); par=[rng.normal(size=k)*3,rng.normal(size=k)*3,rng.normal(size=k)]
        v=val(par,a); st=1.
        for it in range(120):
            q=[x+st*rng.normal(size=k)*rng.integers(0,2,size=k) for x in par]
            vq=val(q,a)
            if vq<v: par,v=q,vq
            else: st=max(st*.97,.05)
        best=min(best,v)
    print(f"a={a}: smallest halfspace mass found {best:.4f}   bound kappa(a)={kappa(a):.4f}",flush=True)
