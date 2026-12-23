"""Referee: does a transversal family W_A={(s,b) in D: s in H, b|P=A} (the largest possible W with constant A) see given test points?
For a test point (s',y) and s in Q compute, by Wolfe-type min-norm iteration with a generator oracle, the distance from 0 to the hull of
Phi(sk,yk)=(sk-s, yk|P-A, (yk-y)v), v=unit(s'-s).  Distance 0 <=> some (s,b) in W_A sees (s',y).  Floating point, exploration only."""
import numpy as np
from scipy.optimize import nnls,minimize
rng=np.random.default_rng(11); ep,c,eta=.01,.8,.1
nz=lambda x:x/np.linalg.norm(x,axis=-1,keepdims=True)
def Yb(u,z,s):                      # batched, (n,6,3)
    ss=(s*s).sum(1);su=(s*u).sum(1); w=(1-ep*ss-ep*su**2)[:,None]*u+2*ep*su[:,None]*s
    k=c*(s[:,0]**2-s[:,1]**2+(u[:,0]**2-u[:,1]**2)*(1-ss)); Pi=np.eye(3)-u[:,:,None]*u[:,None,:]
    KP=np.concatenate([-k[:,None,None]*Pi,eta*Pi],1); return z[:,:,None]*w[:,None,:]+KP-z[:,:,None]*np.einsum('ni,nij->nj',z,KP)[:,None,:]
def dec(x): s=x[:,:3]; r=np.linalg.norm(s,axis=1,keepdims=True); return nz(x[:,3:6]),nz(x[:,6:12]),s/np.maximum(1,r)
def dist(s,s1,y,P,A,iters=60):
    v=nz(s1-s)
    def Phi(x): u,z,t=dec(x); Yy=Yb(u,z,t); return np.concatenate([t-s,(Yy@P-A).reshape(len(x),-1),(Yy-y)@v],1)
    X=rng.normal(size=(3000,12)); F=Phi(X); lb=0
    for it in range(iters):
        l,_=nnls(np.vstack([F.T,30*np.ones(len(F))]),np.r_[np.zeros(F.shape[1]),30.]); l/=l.sum(); g=l@F; n=np.linalg.norm(g)
        if n<1e-5: return n,0
        keep=l>1e-12; X,F=X[keep],F[keep]
        C=np.vstack([X+.05*rng.normal(size=X.shape),rng.normal(size=(1500,12))]); val=Phi(C)@g; j=np.argsort(val)[:3]; new=[]
        for q in j:
            r=minimize(lambda x:float(Phi(x[None])[0]@g),C[q],method='BFGS',options=dict(maxiter=60)); new.append(r.x)
        C=np.vstack([C[np.argsort(val)[:300]],new]); FC=Phi(C); lb=max(lb,FC.dot(g).min()/n)
        if n-lb<.05*n: break
        X=np.vstack([X,C]);F=np.vstack([F,FC])
    return n,lb
def grid(d,P,s0,h):
    R=np.sqrt(1-s0@s0); G=[s0]
    dirs=[P[:,0],-P[:,0]] if d==1 else [P@np.array([np.cos(q),np.sin(q)]) for q in 2*np.pi*np.arange(6)/6]
    for q in dirs:
        for t in (.5*h,2*h,.5*R): G.append(s0+t*q)
    return G
# control: A taken from the test point itself -> must be seen (distance ~0)
for d in (1,2):
    Q,_=np.linalg.qr(rng.normal(size=(3,3))); P=Q[:,:d]; u=Q[:,2]; s0=.3*u; z=nz(rng.normal(size=6)); y0=Yb(u[None],z[None],s0[None])[0]
    s1=s0+.2*u; y1=Yb(u[None],z[None],s1[None])[0]
    print("control d=%d (seen by construction): dist = %.1e"%(d,dist(s0,s1,y1,P,y0@P)[0]),flush=True)
for d in (1,2):
    for case in range(3):
        Q,_=np.linalg.qr(rng.normal(size=(3,3))); P=Q[:,:d]; nu=Q[:,2]; s0=rng.uniform(-.5,.5)*nu
        if case==0: A=np.zeros((6,d))
        else: A=(rng.dirichlet(np.ones(3))[:,None,None]*Yb(nz(rng.normal(size=(3,3))),nz(rng.normal(size=(3,6))),np.repeat(s0[None],3,0))).sum(0)@P
        worst=0
        for t in range(3):
            u=nz(nu+(0 if t==0 else .1)*(P@rng.normal(size=d))); z=rng.normal(size=6); h=.2
            B=np.hstack([A,Yb(nu[None],np.eye(6)[:1],s0[None])[0]@P]); q,rr=np.linalg.qr(np.hstack([A,np.vstack([np.eye(3)*0,np.eye(3)])])); z=nz(z-np.linalg.pinv(A.T)@(A.T@z))
            s1=s0+h*u; y=Yb(u[None],z[None],s1[None])[0]
            r=[dist(s,s1,y,P,A,25) for s in grid(d,P,s0,h)]; mn=min(a for a,b in r); ml=min(b for a,b in r); worst=max(worst,ml)
        print("d=%d case %d: some test point has distance >= %.4f (sampled lower bound) from being seen at every grid s"%(d,case,worst),flush=True)
print("DONE")
