#!/usr/bin/env python3
"""Referee's checks for d>=4 (floating point), independent of verify.py.
1: exact LP form of Step 3: min over tau of max over admissible (i,v) of tau.v_C + 2(1+sum v_C) must be > 0.
2: P0 built by solving its defining linear conditions; min over 2-planes of the projected diameter, and its growth in b."""
import itertools, math, numpy as np
from scipy.optimize import linprog, minimize
pi=lambda i:[j for j in (0,1,2) if j!=i] if i<3 else [0,1]
print("1. LP value (must be positive)")
for d in range(4,10):
    worst=9
    for g,h in itertools.combinations(range(d),2):
        C=[c for c in range(d) if c not in(g,h)]; A=[];r=[]
        for w in itertools.product((1,-1),repeat=len(C)):
            v=dict(zip(C,w)); v[g]=v[h]=1
            if any(v[i]==-1 and v[pi(i)[0]]==v[pi(i)[1]] for i in C):
                A.append(list(w)+[-1]); r.append(-2*(1+sum(w)))
        s=linprog([0]*len(C)+[1],A_ub=A,b_ub=r,bounds=[(None,None)]*(len(C)+1)); assert s.status==0; worst=min(worst,s.fun)
    print("   d=%d: %.6f"%(d,worst)); assert worst>1e-6
print("2. min over planes")
def pts(d,b):
    A=np.linalg.cholesky((1+b)*np.eye(d)-b*np.ones((d,d))); Ai=np.linalg.inv(A); out={}   # rows of A = a_i, any isometric copy
    for i in range(d):
        for v in itertools.product((1,-1),repeat=d):
            if v[pi(i)[0]]!=v[pi(i)[1]]: continue
            c=np.array(v)*(1-b)/2; c[i]=0; p=Ai@c+v[i]*A[i]/2
            assert np.all(np.abs(np.delete(A@(p-v[i]*A[i]/2),i))<=(1-b)/2+1e-12); out[tuple(np.round(p,11))]=p
    return np.array(list(out.values())),A
def diam(P,q): Z=P@q; return math.sqrt(((Z[:,None]-Z[None])**2).sum(-1).max())
rng=np.random.default_rng(5)
for d,bs in ((4,(.003,.01,.03,.1,.15)),(5,(.003,.01,.03,.1,.15)),(6,(.01,.1))):
    for b in bs:
        P,A=pts(d,b); best=9
        def f(z,t):
            q=np.linalg.qr(z.reshape(d,2))[0]; r=((P@q)**2).sum(1); m=r.max(); return m+np.log(np.exp(t*(r-m)).sum())/t
        S=[A[list(I)].T+.02*rng.normal(size=(d,2)) for I in itertools.combinations(range(d),2)]+[rng.normal(size=(d,2)) for _ in range(12)]
        for z in S:
            z=z.ravel()
            for t in (30,300,3000,3e4,3e5): z=minimize(f,z,args=(t,)).x
            best=min(best,diam(P,np.linalg.qr(z.reshape(d,2))[0]))
        print("   d=%d b=%.3f: min diam %.5f, (min diam - sqrt2)/b = %.4f"%(d,b,best,(best-2**.5)/b)); assert best>2**.5
print("DONE")
