"""Step 9: truncated Newton solution, n=3 (and 5), own section code.
Unknowns: r_0 and r_l, l odd <= LM, l != 3; r_3 = eps fixed; optional prescribed even modes.  Equations: odd Z-coefficients
(l odd <= LM) of th -> A(th,h).  Independent evaluation: finer al-grid, off-grid angles."""
import numpy as np,sys
from ref_section import *
def solve(n,eps,LM,even={},verbose=False):
    h=np.sqrt(3/(n+2)); lam=(n-2)/2
    t,wt=leg(2*LM+20); tp=t>0; th=np.arccos(t); wt=wt*(1-t*t)**(lam-.5)
    NA=max(300,4*LM) 
    odd=np.arange(1,LM+1,2); un=[0]+[l for l in odd if l!=3]
    c=np.zeros(LM+1); c[0]=1; c[3]=eps
    for l,x in even.items(): c[l]=x*eps
    Zt=Zall(LM,t,n); P=(Zt*wt)/((Zt**2)@wt)[:,None]; P=P[odd]
    for it in range(12):
        A,J=section(c,th,h,n,NA,jac=True); F=P@A; dx=np.linalg.solve((P@J)[:,un],-F); c[un]+=dx
        if verbose: print('   it',it,np.max(abs(F)))
        if np.max(abs(dx))<1e-14: break
    sv=np.linalg.svd((P@J)[:,un],compute_uv=False)
    tt=np.linspace(0,np.pi/2,241); d=section(c,tt,h,n,NA+177)-section(c,np.pi-tt,h,n,NA+177)
    x=np.linspace(-1,1,2001); Z=Zall(LM,x,n); R=c@Z; Ro=c[odd]@Z[odd]
    ph=np.linspace(0,np.pi,1501); g=c@Zall(LM,np.cos(ph),n); dp=ph[1]-ph[0]
    g1=np.gradient(g,dp,edge_order=2); g2=np.gradient(g1,dp,edge_order=2); curv=(g*g+2*g1*g1-g*g2)[3:-3].min()
    return c,np.max(abs(d)),R.min()-h,curv,np.max(abs(Ro)),sv[-1]
if __name__=='__main__':
    for n in (3,5):
        for eps in (.01,.03,.1):
            for LM in (7,11,17,25,35,49,69):
                c,res,gap,cu,odd,sv=solve(n,eps,LM)
                print(f'n={n} eps={eps} LM={LM} max|A(h)-A(-h)|={res:.2e} min R-h={gap:.3f} min curv={cu:.3f} max|odd R|/eps={odd/eps:.3f} (c0-1)/eps^2={(c[0]-1)/eps**2:.3f} smin={sv:.1e} tail c={abs(c[LM]):.1e}',flush=True)
