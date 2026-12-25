"""Floating-point stress test of bound (10) of PROOF.md for a very irregular Lambda: atoms u_k=exp(-s_k) with
u_k*nu({u_k})=1, s_k=10*3^k (so V jumps by a factor e per unit of L before each atom), and nu_1 with atoms
l_j=2^j, weight 2^-j/j^2 (finite log moment, infinite moments of order >1). Small-u limit of the jumps is used."""
import numpy as np
ds=0.02; smax=9000.; s=np.arange(0,smax,ds); sk=10.*3.**np.arange(0,6)
lj=2.**np.arange(1,14); wj=2.**-np.arange(1,14)/np.arange(1,14)**2
sig=lambda z:1/(1+np.exp(np.clip(z,-700,700)))
def cum(f): return np.concatenate([[0],np.cumsum((f[1:]+f[:-1])/2)*ds])
beta=((1-np.exp(-lj))*wj).sum()
y=np.exp(-s)
It=sum(sig(k-s) for k in sk)+sum((u:=1-np.exp(-l))**2/(y+u)*w for l,w in zip(lj,wj))      # u/(y+u), a_k=1
St=sum(sig(k-s)*sig(s-k) for k in sk)+sum((u:=1-np.exp(-l))**2*y/(y+u)**2*w for l,w in zip(lj,wj))
Gb=sum(np.exp(-abs(s-k)) for k in sk)+y*wj.sum()
c1=.5*np.exp(-4*np.log(2))*1.; K=2/c1; print("beta",round(beta,3),"I~ final",It[-1])
for N in (20,100,500,2000,8000):
    Fp=St/(1+It)*np.exp(-np.maximum(s-N,0)); F=cum(Fp); at=lambda g,t:np.interp(t,s,g)
    J=sum(w*(at(F,s+l)-F) for l,w in zip(lj,wj)); Pp=J/(1+It); P=cum(Pp)
    for name,KK in (("K=2/c1",K),("K=2",2.)):
        g=F-KK*P; gp=Fp-KK*Pp; A=sum(w*(1-np.exp(-l)*y)*(at(g,s+l)-g) for l,w in zip(lj,wj))
        for k in sk:
            d=s-k                                   # d=log(u/y)
            x=np.exp(np.clip(d,-30,0)); b=(at(g,np.maximum(s-np.log1p(x),0))-g)/x
            A=A+np.where(d>0,gp,np.where(d>-6,gp+b,0))
        m=(It>=2*beta+1)&(s<smax-1000)&(s>1)
        print(f"N={N:5d} {name}: F_N(inf)={F[-1]:.3f} Psi_N/F_N={P[-1]/F[-1]:.3f} sup A'Phi/Gbar={np.max(A[m]/np.maximum(Gb[m],1e-300)):.3g}  sup A'Phi={A[m].max():.3g}")
