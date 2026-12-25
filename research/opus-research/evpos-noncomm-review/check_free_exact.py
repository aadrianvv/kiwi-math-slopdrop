"""Independent plausibility check (floating point, no random matrices; NOT part of any proof).  Runs in seconds, numpy only.
x = lambda_root(1_A)/eps^{1/p}, |A| = eps, so ||x||_p = 1.  Q^n x = sum_{K=0}^{2^n-1} sum_{2^K copies} s_K (p_b - eps),
s_K = 2^{-K/p} eps^{-1/p}, with p_b free projections of trace eps.  Z = Q^n x + m, m = tau(Z).
R-transform of s*p_b at -u (u>0):  R1 = 2 s eps / (1+us+sqrt((1+us)^2-4us eps)), so R_Z(-u) = sum c R1 and -1/u+R_Z(-u) = -S with
tau(1/(Z+S)) = u.  Hence
  bottom of the spectrum of Q^n x = max_u -(1/u + sum c (s eps - R1)),
  tau(Z^p) = sin(pi(p-1))/pi * int_0^oo S^{p-2} tau(Z^2/(Z+S)) dS,   tau(Z^2/(Z+S)) = (m-R) + u R^2.
'commuting' = essential infimum of Q^n x when the free copies are replaced by classically independent ones (= -m).
"""
import numpy as np
def data(p,n,eps):
    K=np.arange(2**n,dtype=float); return 2**K,2**(-K/p)*eps**(-1/p)
def RD(u,c,s,eps):                       # R(-u) and m-R(-u), both without cancellation
    a=u[:,None]*s; q=np.sqrt((1-a)**2+4*a*(1-eps)); d=1+a+q
    dm=np.where(a<1,4*a*(1-eps)/(q+np.abs(1-a)),a-1+q)
    w=c*s*eps; return (w*2/d).sum(1),(w*dm/d).sum(1)
def bottom(p,n,eps):
    c,s=data(p,n,eps); lo,hi=-80.,200.
    for _ in range(6):
        t=np.linspace(lo,hi,600); u=np.exp(t); v=-(1/u+RD(u,c,s,eps)[1]); i=v.argmax(); h=t[1]-t[0]; lo,hi=t[i]-h,t[i]+h
    return v[i],(c*s*eps).sum()
def norm(p,n,eps):
    c,s=data(p,n,eps); u=np.exp(np.linspace(-250,130,60001)); R,D=RD(u,c,s,eps); S=1/u-R
    k=np.argmax((S<=0)|(np.r_[np.diff(S),1]>=0)); u,R,D,S=u[:k],R[:k],D[:k],S[:k]
    F=D+u*R**2; W=S**(p-1)/(p-1); I=(0.5*(F[1:]+F[:-1])*(W[:-1]-W[1:])).sum()+F[-1]*W[-1]
    m=(c*s*eps).sum(); return (np.sin(np.pi*(p-1))/np.pi*I)**(1/p),m
print("A) ||Q^n x||_p for x of norm ~1 and eps -> 0; it lies in [||Z||_p-m, ||Z||_p+m]")
for p,e in ((1.2,200),(1.5,120),(1.8,120)):
    for n in range(5):
        N,m=norm(p,n,2.**-e); print("p=%.1f n=%d  ||Q^n x||_p = %.5f +- %.0e   2^(n/p) = %.5f"%(p,n,N,m,2**(n/p)))
print("B) bottom of the spectrum of Q^n x, minimum over eps = 2^-1..2^-120")
for p in (1.05,1.2,1.4,1.5,1.8,1.95):
    for n in range(9):
        r=[bottom(p,n,2.**-e) for e in range(1,121)]; i=min(range(120),key=lambda j:r[j][0])
        print("p=%.2f n=%d  free %9.3f (eps=2^-%d)   commuting %.2e"%(p,n,r[i][0],i+1,-max(x[1] for x in r)))
print("C) T(t) is not positive: with N = |I_n| and N*eps < 1 the projections 1-p_b have a common nonzero subprojection, on which")
print("   E_n T(t)lambda_root(1_A) = eps(1 - q), q = e^{-ct} t^n/n! sum_b W_b (rotation and the constant -c do not matter)")
from math import lgamma,log
for p,c in ((1.5,1.3),(1.2,1.4)):
    for t in (.01,1.,10.,30.):
        for n in range(1,12):                      # log of the largest term K=2^n-1 of sum_K 2^{K(1-1/p)}
            if -c*t+n*log(t)-lgamma(n+1)+(2**n-1)*(1-1/p)*log(2)>0: print("p=%.1f c=%.1f t=%g: negative already at level n=%d"%(p,c,t,n)); break
