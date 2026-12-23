"""Newton with optional even modes and optional least squares (equations up to l<=FAC*LM); prints decay of odd coefficients,
and the rotation number of the chord map (chords tangent to the circle of radius h) of the computed meridian."""
import numpy as np,sys
from ref_section import *
def solve2(n,eps,LM,even={},fac=1,its=15,c0=None):
    h=np.sqrt(3/(n+2)); lam=(n-2)/2; LE=int(fac*LM)|1; E=max([0]+list(even)); M=max(LM,E)
    t,wt=leg(LM+LE+20); tp=t>0; wt=wt*(1-t*t)**(lam-.5); th=np.arccos(t)
    odd=np.arange(1,LM+1,2); eo=np.arange(1,LE+1,2); un=[0]+[l for l in odd if l!=3]
    c=np.zeros(M+1); c[0]=1; c[3]=eps
    for l,x in even.items(): c[l]=x
    Zt=Zall(LE,t,n); P=(Zt*wt)/((Zt**2)@wt)[:,None]; P=P[eo]
    NA=max(300,5*LM)
    for it in range(its):
        A,J=section(c,th,h,n,NA,jac=True); F=P@A; dx=np.linalg.lstsq((P@J)[:,un],-F,rcond=None)[0]; c[un]+=dx
        if np.max(abs(dx))<1e-13: break
    tt=np.linspace(0,np.pi/2,121); d=section(c,tt,h,n,NA+177)-section(c,np.pi-tt,h,n,NA+177)
    return c,np.max(abs(d))
def rot(c,n,N=4000):
    h=np.sqrt(3/(n+2)); LM=len(c)-1
    R=lambda p:float(c@Zall(LM,np.array([np.cos(p)]),n)[:,0])
    # polar angle p -> next p' = p+a1+a2 : foot direction th=p+arccos(h/R(p)); then p'=th+s, R(p')cos s=h
    p=.3; p0=p
    for i in range(N):
        th=p+np.arccos(h/R(p)); s=np.arccos(h)
        for _ in range(60):
            s1=np.arccos(h/R(th+s)); 
            if abs(s1-s)<1e-15: break
            s=s1
        p=th+s1
    return (p-p0)/(2*np.pi*N)
if __name__=='__main__':
    n=3
    for eps in (.02,.03,.033):
        for LM,fac in ((49,1),(49,1.6),(69,1),(69,1.5)):
            c,r=solve2(n,eps,LM,fac=fac); print(eps,LM,fac,'res %.1e'%r,' '.join(f'{l}:{c[l]:.0e}' for l in range(21,LM+1,4)),flush=True)
        print('   rotation number',rot(c,n),'ball',np.arccos(np.sqrt(.6))/np.pi,'17/78=',17/78,flush=True)
