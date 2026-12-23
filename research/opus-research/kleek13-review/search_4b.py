"""Referee: adversarial search against (4.b)/(4.5). Floating point, exploration only."""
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
# --- (4.b): try to choose (P,s0,A) so that EVERY sampled admissible u has a unit a in P with Aa=K_u Pi_u a.
# A positive minimum of max_u sigma_min means that finitely many u already contradict (4.b).
def score(x,d,rank,smax=.9):
    P,_=np.linalg.qr(x[:3*d].reshape(3,d)); N=np.linalg.svd(P.T)[2][d:].T
    s0=N@x[6:6+N.shape[1]]; r=np.linalg.norm(s0); s0=s0*(smax*np.tanh(r)/(r+1e-15))
    if rank==1: t=np.arctan2(x[15],x[14]); k=np.array([np.cos(t),np.sin(t)]); A=np.outer(x[8:14],k); dirs=[P@k,-P@k]
    elif d==1: A=x[8:14].reshape(6,1); dirs=[P[:,0],-P[:,0]]
    else: A=x[8:20].reshape(6,2); dirs=[P@np.array([np.cos(q),np.sin(q)]) for q in 2*np.pi*np.arange(5)/5]
    bases=[N[:,0]] if d==2 else [np.cos(q)*N[:,0]+np.sin(q)*N[:,1] for q in np.pi*np.arange(4)/4]
    pin=np.linalg.pinv(A.T,rcond=1e-9); m=0
    for b in bases:
        for ph in (0,.03,.1,.3,.6):
            for dr in (dirs if ph else dirs[:1]):
                u=np.cos(ph)*b+np.sin(ph)*dr; g=P.T@w(u,s0); xi=pin@g
                if np.linalg.norm(A.T@xi-g)>1e-9 or xi@xi>=1: continue
                B=A-Kmat(u,s0)@(P-np.outer(u,u@P)); G=B.T@B
                m=max(m,np.sqrt(max(0,np.linalg.eigvalsh(G)[0])))
    return m
for d,rk,n in ((1,1,16),(2,2,20),(2,1,16)):
    best=9; r1=None if d==1 else rk
    for k in range(int(sys.argv[1]) if len(sys.argv)>1 else 12):
        x0=rng.normal(size=n); x0[8:14 if rk==1 else 20]*=rng.choice([.05,.2,.6])
        r=minimize(score,x0,args=(d,r1),method='Nelder-Mead',options=dict(maxfev=900,adaptive=True)); best=min(best,r.fun)
    print("(4.b) d=%d rank A=%d |s0|<=.9: min over (P,s0,A) of max over sampled admissible u of sigma_min = %.5f"%(d,rk,best),flush=True); assert best>1e-6
print("DONE")
