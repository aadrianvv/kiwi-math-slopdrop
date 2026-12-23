"""(a) Lemma 7 with own section code: [D^2 A(1)[Z_3,Z_m]]_3 / K versus -h Z_3'(h) (m=0) and 0 (m=8,10).
(b) the system in the author's form: A(.,h) = c + s1 Z_8 + s2 Z_10 with free s1,s2; r_3=eps, r_8=eps*x, r_10=eps*y prescribed,
    all other Z-coefficients of R (even and odd) and r_0 unknown; convergence in the truncation LM, and singular values/eps."""
import numpy as np
from ref_section import *
from scipy.integrate import quad
def proj(LM,n):
    lam=(n-2)/2; t,wt=leg(2*LM+20); wt=wt*(1-t*t)**(lam-.5); Z=Zall(LM,t,n); return np.arccos(t),(Z*wt)/((Z**2)@wt)[:,None]
for n in (3,5,6):
    h=np.sqrt(3/(n+2)); th,P=proj(12,n); K=(1-h*h)**((n-3)/2)*quad(lambda a:np.sin(a)**(n-3),0,np.pi)[0]; e=1e-4
    def J(s): c=np.zeros(13); c[0]=1; c[3]=s; return section(c,th,h,n,jac=True)[1]
    M=(P@(J(e)-J(-e)))/(2*e)/K
    z=Zall(3,np.array(h),n); print('n',n,'-hZ3\'(h)=%.6f'%(-h*dZall(z,np.array(h),n)[3]),' m=0,2,4,6,8,10,12:',np.round(M[3,[0,2,4,6,8,10,12]],6))
for n,eps in ((3,.01),(3,.02),(5,.01),(5,.03)):
  for LM in (15,25,35,45):
    h=np.sqrt(3/(n+2)); th,P=proj(LM,n); x,y=.3,-.4
    c=np.zeros(LM+1); c[0]=1; c[3]=eps; c[8]=eps*x; c[10]=eps*y
    eq=[l for l in range(1,LM+1) if l not in(8,10)]; un=[l for l in range(LM+1) if l not in(3,8,10)]
    for it in range(8):
        A,Ja=section(c,th,h,n,300,jac=True); F=(P@A)[eq]; dx=np.linalg.solve((P@Ja)[np.ix_(eq,un)],-F); c[un]+=dx
        if max(abs(dx))<1e-14: break
    t2=np.linspace(0,np.pi,101); A=section(c,t2,h,n,440); a=(P@section(c,th,h,n,300))
    E=a[0]+a[8]*Zall(10,np.cos(t2),n)[8]+a[10]*Zall(10,np.cos(t2),n)[10]
    d=section(c,t2,h,n,440)-section(c,np.pi-t2,h,n,440)
    print(f'n={n} eps={eps} LM={LM} max|A-E|={np.max(abs(A-E)):.1e} max|A(h)-A(-h)|={np.max(abs(d)):.1e} s1,s2={a[8]:.3e},{a[10]:.3e} |c_LM|={abs(c[LM]):.0e}',flush=True)
