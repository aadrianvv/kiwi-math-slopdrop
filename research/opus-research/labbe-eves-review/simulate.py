"""Monte Carlo (evidence only) of (s=log 1/y, q) under P^A.  Lambda(du)=du/max(1,log 1/u)^p on (0,1/2];
nu_1 = law of 1-exp(-X), P(X>x)=x^-a, x>=1.  Births simulated for u>eps*y (thinning); deaths with u<=1/2
replaced by their mean drift; births from nu_1 included.  Prints E[4q(1-q)] and share of paths with q in (.01,.99)."""
import numpy as np
rng=np.random.default_rng(1); eps=.1; n=4000
def run(p,a,T):
    prim=lambda s: np.where(s<=1,s,1+(np.log(np.maximum(s,1)) if p==1 else (np.maximum(s,1)**(1-p)-1)/(1-p)))
    s=np.full(n,5.); q=np.full(n,.5); t=np.zeros(n); R=1/eps+1; out=[]; k=0; D0=prim(np.log(2))
    marks=[1,10,100,1000]; marks=[m for m in marks if m<=T]
    snap={m:None for m in marks}
    for m in marks:
        while True:
            act=t<m
            if not act.any(): break
            dt=rng.exponential(1/R,n)*act; t+=dt
            s=s+dt*(prim(s+np.log(1/eps))-D0)
            big=(rng.random(n)<1/R)&act; X=rng.random(n)**(-1/a)
            y=np.exp(-s); lw=np.log(eps)-np.log(rng.random(n))      # w=u/y density eps/w^2 on (eps,oo)
            lu=lw-s; ok=(~big)&act&(lu<=-np.log(2)); u=np.exp(np.minimum(lu,0))
            ok&=rng.random(n)<np.maximum(1,-lu)**-p*(1-u)
            uX=-np.expm1(-X); bb=big&(rng.random(n)<(1-uX)*y)
            s=np.where(big&~bb,s+X,s)
            w=np.exp(lw); w=np.where(bb,uX/np.maximum(y,1e-300),w); uu=np.where(bb,uX,u); b=ok|bb
            fac=(1-uu)+w; r=w/fac; e=rng.random(n)<q
            q=np.where(b,(1-r)*q+r*e,q); s=np.where(b,np.maximum(s-np.log(fac),1e-9),s)
        out.append((m,np.mean(4*q*(1-q)),np.mean((q>.01)&(q<.99)),np.median(s)))
    print("p=%g a=%g"%(p,a)," | ".join("t=%d E4q(1-q)=%.3f P(mid)=%.3f med s=%.2g"%o for o in out),flush=True)
run(1,.5,1000); run(.5,.25,1000); run(.5,1.5,1000); run(0.,1.5,10); run(0.,.25,10)
