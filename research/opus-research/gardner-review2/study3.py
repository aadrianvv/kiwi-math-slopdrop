"""resolution study of the R^3 pair + floor: best |dL| for the same amplitude of f when theta is NOT the singular one."""
import sys, os
from pair3 import *; from verify3 import report
a,be,amp,s0=10,.45,2e-4,1e-3; TH=1.4918316; out=sys.argv[1] if len(sys.argv)>1 else '.'
def dL(par,co,m=30):
    rng=np.random.default_rng(5); z=rng.uniform(0,1,m)**2; C=Circle(a,z,rng.uniform(0,PI/4,m),20); v=[]
    for sg in(1,-1):
        q,qt,qp=gauge(par,co,sg,C.t,C.phi); v.append(length(C,q,qt*C.t1+qp*C.ph1))
    return np.abs(v[0]-v[1]).max()
if sys.argv[-1]=='floor':
    # mode 4 alone: minimise the weighted residual of the linearised operator with f(equator)=s0, theta fixed
    n,J=32,2; z=colloc(n,a); C=Circle(a,z,0*z,16); B=basis(np.abs(C.t),C.phi,n,J,a); sg=np.sign(C.t)[...,None]
    B0=B[0][...,n:]; B1=(sg*B[1][...,n:])*C.t1[...,None]+B[2][...,n:]*C.ph1[...,None]; nrm=basis(np.array([0.]),np.array([0.]),n,J,a)[0][0][n:]
    for th in(0,.5,1.,1.4,1.4918316,1.6,2.):
        q,qt=base(th,be,C.t); _,d0,d1=length(C,q,qt*C.t1,True); M=2*(np.einsum('ij,ijk->ik',d0,B0)+np.einsum('ij,ijk->ik',d1,B1))
        big=1e6; co=np.linalg.lstsq(np.vstack([M,nrm*big]),np.append(np.zeros(n),s0*big),rcond=1e-15)[0]; t=np.linspace(0,.999,400)
        f=basis(t,0*t,n,J,a)[0][:,n:]@co; print('theta %.4f: least |L_theta f| = %.2e with sup|f| = %.2e'%(th,np.abs(M@co).max(),np.abs(f).max()),flush=True)
    sys.exit()
for n,J in((12,2),(16,2),(20,3),(24,3),(28,4),(34,4),(40,4)):
    par,co=solve(a,be,TH,amp,s0,n,J,iters=6,verbose=False); fn=os.path.join(out,'pair_n%d_J%d.npz'%(n,J)); np.savez(fn,par=np.array(par[:4]),n=n,J=J,b=par[6],co=co)
    r=report(fn,150); print('n=%d J=%d theta=%.9f sup|p+-p-|=%.4e  max|L+-L-|=%.2e (rel %.1e) vol %.9f %.9f  min(p+p\'\')=%.3f %.3f'%(n,J,par[2],r['maxdiff'],r['maxdL'],r['maxrel'],*r['vol'],*r['minconv']),flush=True)
