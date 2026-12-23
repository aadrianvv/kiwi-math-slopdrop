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
print("DONE")
