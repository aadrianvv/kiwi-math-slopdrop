"""(s,q) dynamics, s=log(1/y), written from the jump dynamics of REPORT.md section 2. Evidence only.
Small part of nu: phi(log 1/u) u^-2 du, phi(t)=1/max(1,t).  Births: x=u/y at rate phi(s) x^-2 dx, x>EPS
(q -> q+k(1-q) or q-kq, k=x/(1+x); s -> s-log(1+x)). Deaths with u in (EPS*y,1/2]: drift D(s) (law of large
numbers). Births/deaths with u<EPS*y cancel to first order and are dropped (they carry a fraction ~EPS of the bracket).
nu1: total mass 1, l=log(1/(1-u)) has tail x^-a, x>=1.  a=1/2: infinite log moment. a=2: mean 2."""
import numpy as np, sys
EPS=0.02
def run(a,n=3000,s0=10.,smax=1e40,seed=1):
    g=np.random.default_rng(seed); s=np.full(n,s0); q=np.full(n,.5)
    lev=[1e2,1e4,1e8,1e16,1e24,1e32,1e40]; rec=np.full((len(lev),n),np.nan)
    pred=lambda L:(np.log(s0)+2.3)/(np.log(L)+2.3)
    alive=np.ones(n,bool)
    while alive.any():
        i=np.where(alive)[0]; S=s[i]; Q=q[i]
        dt=0.01*(np.sqrt(S) if a<1 else S)
        k=g.poisson(dt/(EPS*np.maximum(1,S)))          # births in the step
        for j in range(k.max()):
            w=np.where(k>j)[0]; x=EPS/g.random(len(w)); ok=np.log(x)<S[w]-1; w=w[ok]; x=x[ok]
            r=x/(1+x); hit=g.random(len(w))<Q[w]
            Q[w]=np.where(hit,Q[w]+r*(1-Q[w]),Q[w]*(1-r)); S[w]=np.maximum(S[w]-np.log1p(x),.7)
        S=S+dt*(1-np.log(2)+np.log(S+np.log(1/EPS)))
        N=g.poisson(np.minimum(dt,1e15))
        big=N>50
        if a<1: S=S+np.where(big,(N.astype(float)**2)*np.pi/2/g.standard_normal(len(i))**2,0)  # Levy(1/2) limit
        else:   S=S+np.where(big,2.*N,0)
        sm=np.where((N>0)&~big)[0]
        for j in range(N[sm].max() if len(sm) else 0):
            w=sm[N[sm]>j]; S[w]+=g.random(len(w))**(-1/a)
        s[i]=S; q[i]=Q
        for m,L in enumerate(lev):
            z=i[(S>=L)&np.isnan(rec[m,i])]; rec[m,z]=q[z]
        alive=s<smax
    print("a=",a)
    for m,L in enumerate(lev):
        v=rec[m]; print(f"  L=log(1/y)>={L:.0e}  E4q(1-q)={np.mean(4*v*(1-v)):.3f}  frac q in(.05,.95)={np.mean((v>.05)&(v<.95)):.3f}"
              +(f"  heuristic {pred(L):.3f}" if a>1 else ""))
run(.5); run(2.)
