"""Independent check of the constant (floating point, except part 0).
0. kappa = 4(2/27)^{1/4} = (8/3)^{3/4} exactly (4th powers compared as rationals).
1. Laplace route, no Schilder and no optimisation over paths: the claim is equivalent to
   log E exp(th*int|beta|dpsi) ~ th^2 H^2/2.  Then log E e^{mu N} with N ~ Gaussian mixture of
   variance 4u int|beta|dpsi is 2 u^2 mu^4 H^2, and Legendre gives (3/8)(u/H)^{2/3} y^{4/3}.
   We compute the left side by a transfer operator for psi with 6 atoms.
2. Exact decay of the overlap E_P|S cap S'| that controls Lemma 4.2, f = const."""
from fractions import Fraction as F
import numpy as np
from scipy.special import logsumexp
assert F(4)**4*F(2,27)==F(8,3)**3
assert (F(8)/F(3))**3*F(3,8)**3==1            # kappa^{-4/3}=3/8
k=(8/3)**.75; print('kappa',k,' in source normalisation',k/2**.25,' source constant 4; ratio of bounds >=',4*2**.25/k)
rng=np.random.default_rng(5)
t=np.sort(rng.random(6)); w=rng.random(6); w/=w.sum()
ts=np.r_[0,t,1]; H2=sum((ts[i+1]-ts[i])*w[i:].sum()**2 for i in range(6))
print('H=%.5f'%H2**.5)
for th in (5,10,20,40,80):
    L=th*1.2+9; n=1601; x=np.linspace(-L,L,n); dx=x[1]-x[0]
    lp=None; prev=0
    for i in range(6):
        v=t[i]-prev; prev=t[i]
        q=-(x[:,None]-x[None,:])**2/(2*v)-.5*np.log(2*np.pi*v)
        lp=(-x*x/(2*v)-.5*np.log(2*np.pi*v)) if lp is None else logsumexp(q+lp[None,:],axis=1)+np.log(dx)
        lp=lp+th*w[i]*abs(x)
    val=logsumexp(lp)+np.log(dx)
    print('theta %3d  log E exp /(theta^2 H^2/2) = %.4f   (minus log 2 for the two signs: %.4f)'%(th,val/(th*th*H2/2),(val-np.log(2))/(th*th*H2/2)))
# 2: X,X' = w+Z~, w+Z~' ; both in (-rho,0]; lambda^2 |S cap S'| with lambda^2 = rho^{-1} Lam
from scipy.integrate import quad
from scipy.stats import norm
def overlap(d,eta):
    Lam=np.log(1/d); rho=(d*Lam)**.5; tau=d**(1-eta); y=np.linspace(-rho,0,201); y=(y[1:]+y[:-1])/2; dy=rho/200
    def p(l):
        T=np.exp(l); s1=(1+tau/2)*T; s2=2*tau*T
        A,B=np.meshgrid(y,y); U=(A+B)/2; Y=A-B
        return T*np.sum(np.exp(-U*U/2/s1-Y*Y/2/s2))*dy*dy/(2*np.pi*(s1*s2)**.5)
    l=np.linspace(np.log(d)-12,0,300); v=np.array([p(a) for a in l]); I=np.sum((v[1:]+v[:-1])/2)*(l[1]-l[0])
    return I*Lam/rho
for eta in (0.05,0.1,0.5):
    d=[1e-4,1e-8,1e-16,1e-32,1e-64]; o=[overlap(a,eta) for a in d]
    print('eta',eta,'lambda^2 E|S^S\'|:',' '.join('%.3g'%a for a in o),' /(delta^{eta/2}Lam^{5/2}), the bound of (4.2):',' '.join('%.3g'%(b/(a**(eta/2)*np.log(1/a)**2.5)) for a,b in zip(d,o)))
