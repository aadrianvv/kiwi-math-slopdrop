#!/usr/bin/env python3
"""Referee's own check of Claim 1 (independent of kleek11w/verify.py).
Complete (not sampled) test that a finite set X hits every pair (q,u), q in a face F of a polytope Q, u in the
normal cone N(F): a pair is missed iff X = S u S' with <x,q> <= 0 (x in S) and <x,u> <= 0 (x in S').  So for each
face F and each S two small LPs decide it.  margin = min over F,S of max(LP value 1, LP value 2); X hits iff > 0.
Reduction used: C_r = Q_r + rB, and if x hits (q,u) then x hits (q+ru,u); so w(C_r) <= w(Q_r) for every r."""
import itertools, sys, numpy as np
from scipy.optimize import linprog
def lp(A):                       # min over probability vectors b of max_i (A b)_i
    if len(A)==0: return -np.inf
    m,k=A.shape
    r=linprog(np.r_[np.zeros(k),1],A_ub=np.c_[A,-np.ones(m)],b_ub=np.zeros(m),
              A_eq=[np.r_[np.ones(k),0]],b_eq=[1],bounds=[(0,None)]*k+[(None,None)])
    return r.fun
def margin(V,N,c,X):             # Q = conv V = {<N_i,z> <= c_i}
    inc=np.abs(V@N.T-c)<1e-9; assert (V@N.T<=c+1e-9).all()
    faces={}
    for r in range(1,V.shape[1]+1):
        for T in itertools.combinations(range(len(N)),r):
            vs=tuple(np.where(inc[:,T].all(1))[0])
            if vs: faces[vs]=[i for i in range(len(N)) if inc[list(vs),i].all()]
    best=np.inf; n=len(X)
    for vs,fs in faces.items():
        P=X@V[list(vs)].T; U=X@N[fs].T
        for m in range(2**n):
            s=np.array([(m>>i)&1 for i in range(n)],bool)
            best=min(best,max(lp(P[s]),lp(U[~s])))
    return best,len(faces)
def simplex(d):                  # regular simplex, circumradius 1, centroid 0
    p=np.eye(d+1)-1/(d+1); B=np.linalg.svd(p)[2][:d]; p=p@B.T
    return p/np.linalg.norm(p[0])
for d in (2,3):
    p=simplex(d)
    for r in (0.0,0.02,0.1):
        s=(1/d-r)/(1/d); H=1-r   # Q_r = s*Delta x [-H,H]
        V=np.array([np.r_[s*q,e*H] for q in p for e in (1,-1)])
        N=np.array([np.r_[-q,0] for q in p]+[np.r_[np.zeros(d),e] for e in (1,-1)])
        c=np.r_[np.full(d+1,s/d),H,H]
        sg=0.1; X=np.array([np.r_[-q,-sg] for q in p]+[np.r_[np.zeros(d),1]])
        m,nf=margin(V,N,c,X)
        bad,_=margin(V,N,c,X[:-1])          # control: one vector removed
        X2=X+1e-2*np.random.default_rng(0).normal(size=X.shape)
        gen,_=margin(V,N,c,X2)              # generic perturbation still works (relevant to McMinn)
        # five facets of C_r: F_i shifted by r*N_i.  opposite in relative interiors <=> LP with strict slack
        FC=[[V[j]+r*N[i] for j in range(len(V)) if abs(V[j]@N[i]-c[i])<1e-9] for i in range(len(N))]
        mn=np.inf
        for A,B in itertools.combinations(FC,2):
            A=np.array(A);B=np.array(B);a,b=len(A),len(B)
            # sum a_i A_i + sum b_j B_j = 0, all weights >= t, sum a_i = 1; maximise t
            R=linprog(np.r_[np.zeros(a+b),-1],A_ub=np.c_[-np.eye(a+b),np.ones(a+b)],b_ub=np.zeros(a+b),
              A_eq=np.r_[np.c_[A.T,B.T,np.zeros(d+1)],[np.r_[np.ones(a),np.zeros(b+1)]]],b_eq=np.r_[np.zeros(d+1),1],
              bounds=[(None,None)]*(a+b+1))
            mn=min(mn,-R.fun if R.success else -9)
        print(f"n={d+1} r={r}: |X|={len(X)} faces={nf} margin={m:.4f} perturbed={gen:.4f} without last={bad:.4f}; "
              f"{len(FC)} facets pairwise opposite, slack={mn:.4f}")
        assert m>0 and gen>0 and mn>0 and bad<=1e-9
# n = 3: sampled test directly on the smooth body C_r, r = 0.1, by type of boundary point
rng=np.random.default_rng(5); p=simplex(2); r=.1; s=.8; H=.9
X=np.array([np.r_[-q,-.1] for q in p]+[[0,0,1.]])
u=rng.normal(size=(400000,3)); u[:100000,2]*=1e-3; u[100000:200000,:2]*=1e-3; u/=np.linalg.norm(u,axis=1)[:,None]
q=np.c_[s*p[(u[:,:2]@p.T).argmax(1)],H*np.sign(u[:,2])]          # rounded vertices
k=rng.integers(0,3,400000); a=rng.random(400000)[:,None]; A=s*p[k];B=s*p[(k+1)%3]; n1=-p[(k+2)%3]
th=rng.random(400000)*np.pi/2; e=rng.choice([1,-1],400000)
uh=np.c_[np.cos(th)[:,None]*n1,e*np.sin(th)]; qh=np.c_[a*A+(1-a)*B,H*e]   # rounded horizontal edges
al=rng.random(400000)[:,None]; w=-al*p[(k+1)%3]-(1-al)*p[(k+2)%3]; w/=np.linalg.norm(w,axis=1)[:,None]
uv=np.c_[w,np.zeros(400000)]; qv=np.c_[s*p[k],H*(2*rng.random(400000)-1)]  # rounded vertical edges
us=np.c_[n1,np.zeros(400000)]; qs=np.c_[a*A+(1-a)*B,H*(2*rng.random(400000)-1)] # side facets
b=rng.dirichlet([.5]*3,400000); ut=np.c_[np.zeros((400000,2)),e]; qt=np.c_[s*b@p,H*e] # top, bottom
for nm,Q,Uu in (("vertices",q,u),("horiz. edges",qh,uh),("vert. edges",qv,uv),("sides",qs,us),("top/bottom",qt,ut)):
    y=Q+r*Uu; v=np.minimum(y@X.T,Uu@X.T).max(1); print(f"  {nm:13s} min margin {v.min():.4f}"); assert v.min()>0
print("prism OK")
