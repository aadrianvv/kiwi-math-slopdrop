"""Referee's adversarial floating-point tests (exploration, not proof)."""
import numpy as np, sys
from scipy.optimize import minimize
rng=np.random.default_rng(7)
ep,c,eta=.01,.8,.1
nz=lambda x:x/np.linalg.norm(x)
U=lambda k:nz(rng.normal(size=k))
def inball(x): r=np.linalg.norm(x); return x if r<=1 else x/r
def kap(u,s): return c*(s[0]**2-s[1]**2+(u[0]**2-u[1]**2)*(1-s@s))
def Kmat(u,s): return np.vstack([-kap(u,s)*np.eye(3),eta*np.eye(3)])
def w(u,s): return (1-ep*s@s-ep*(s@u)**2)*u+2*ep*(s@u)*s
def Y(u,z,s):
    KP=Kmat(u,s)@(np.eye(3)-np.outer(u,u)); return np.outer(z,w(u,s))+KP-np.outer(z,z@KP)
rho=lambda u,s:1-ep*(s@s-(s@u)**2)
# --- Lemma 1: minimise deficit / dist^2 to +-(u,zeta)
def f1(x):
    s=inball(x[:3]);u,u2=nz(x[3:6]),nz(x[6:9]);z,z2=nz(x[9:15]),nz(x[15:21])
    g=rho(u,s)-z@Y(u2,z2,s)@u
    d=min(((u-u2)**2).sum()+((z-z2)**2).sum(),((u+u2)**2).sum()+((z+z2)**2).sum()); return g/(d+1e-14)
best=9
for k in range(150):
    x0=rng.normal(size=21)
    if k%2: x0[6:9]=x0[3:6]+10**rng.uniform(-3,0)*rng.normal(size=3); x0[15:21]=x0[9:15]+10**rng.uniform(-3,0)*rng.normal(size=6)
    r=minimize(f1,x0,method='BFGS',options=dict(maxiter=300)); best=min(best,r.fun)
print("Lemma 1: adversarial min of deficit/dist^2 = %.5f (must be > 0)"%best,flush=True); assert best>0
# --- Lemma 2: 3-point hull; minimise (rho_u(s)-zeta.beta u)/|beta-y_{u,zeta}(s)|^2
def f2(x):
    n=3; l=np.abs(x[:n])+1e-9; l/=l.sum(); u,z=nz(x[3:6]),nz(x[6:12]); s=0;b=0
    for k in range(n):
        t=x[12+12*k:24+12*k]; sk=inball(t[:3]); s=s+l[k]*sk; b=b+l[k]*Y(nz(t[3:6]),nz(t[6:12]),sk)
    return (rho(u,s)-z@b@u)/(((b-Y(u,z,s))**2).sum()+1e-12)
best=9
for k in range(40):
    x0=rng.normal(size=48)
    if k%2:
        for j in range(3): x0[15+12*j:24+12*j]=x0[3:12]+10**rng.uniform(-2,0)*rng.normal(size=9)
    r=minimize(f2,x0,method='BFGS',options=dict(maxiter=200)); best=min(best,r.fun)
print("Lemma 2: adversarial min of deficit/|beta-y|^2 = %.5f (must be > 0)"%best,flush=True); assert best>0
# --- Lemma 3(i): V_s sees random points of D, constructively
bad=0
for _ in range(20000):
    n=rng.integers(1,5); l=rng.dirichlet(np.ones(n)*.5); s1=0;b1=0
    for k in range(n): sk=inball(rng.normal(size=3)*rng.choice([.3,1,3])); s1=s1+l[k]*sk; b1=b1+l[k]*Y(U(3),U(6),sk)
    s=inball(rng.normal(size=3)*rng.choice([.3,1,3])); d=s1-s; u=nz(d); v=b1@u; q=np.linalg.norm(v); z=v/q; t=q/rho(u,s)
    assert t<=1+1e-12
    b=(1+t)/2*Y(u,z,s)+(1-t)/2*Y(u,-z,s); bad=max(bad,np.linalg.norm((b1-b)@d))
print("Lemma 3(i): worst visibility defect from V_s = %.1e"%bad,flush=True); assert bad<1e-12
# --- (4.b): try to choose (P,s0,A) so that EVERY sampled admissible u has a in P with Aa=K_u Pi_u a.
def score(x,d,smax=.9,rank=None):
    if d==1: a=nz(x[:3]); P=a[:,None]
    else: P,_=np.linalg.qr(x[:6].reshape(3,2))
    N=np.linalg.svd(P.T)[2][d:].T                      # basis of P-perp
    s0=N@x[6:6+N.shape[1]]; r=np.linalg.norm(s0); s0=s0*(smax*np.tanh(r)/(r+1e-15))
    A=x[8:8+6*d].reshape(6,d)
    if rank==1: A=np.outer(x[8:14],nz(x[14:16]))
    out=[]
    for th in range(9 if d==2 else 8):
        base=N[:,0] if N.shape[1]==1 else np.cos(th*np.pi/4)*N[:,0]+np.sin(th*np.pi/4)*N[:,1]
        for ph in (0,.05,.15,.3,.6):
            for sg in ((0,) if d==1 else (0,1,2,3,4)):
                dirp=P[:,0] if d==1 else P@np.array([np.cos(sg*2*np.pi/5),np.sin(sg*2*np.pi/5)])
                u=np.cos(ph)*base+np.sin(ph)*dirp; g=P.T@w(u,s0)
                xi=np.linalg.pinv(A.T,rcond=1e-9)@g
                if np.linalg.norm(A.T@xi-g)>1e-9 or np.linalg.norm(xi)>=1: continue
                out.append(np.linalg.svd(A-Kmat(u,s0)@(np.eye(3)-np.outer(u,u))@P,compute_uv=False)[-1])
        if d==2: break
    return max(out)
for d,rk,n in ((1,None,8+6),(2,None,8+12),(2,1,16)):
    best=9
    for k in range(40):
        x0=rng.normal(size=n); x0[8:]*=rng.choice([.1,.5,1])
        r=minimize(score,x0,args=(d,.9,rk),method='Nelder-Mead',options=dict(maxiter=1500,maxfev=1500)); best=min(best,r.fun)
    print("(4.b) d=%d rank=%s |s0|<=.9: min over A of max over admissible u of sigma_min = %.5f (must be > 0)"%(d,rk,best),flush=True); assert best>1e-6
print("DONE")
