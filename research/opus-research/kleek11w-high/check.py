#!/usr/bin/env python3
"""Sanity checks for PROOF.md (not part of the proof).
1. Evaluates (logarithms of) the two terms of inequality (*) for concrete n, k.
2. Lemma 2 (greedy projection) on random and on clustered instances.
3. The projection tail bound against Monte Carlo."""
import numpy as np
from math import log, ceil, sqrt, e
def star(n,j,s,N):
    """natural log of (net size)*(P(X~ survives)); must be < 0."""
    k=2*(n-j)+1; R=ceil(4/s**4); c=j-R
    if c<1 or e*n*s*s/c>=1: return float('inf'),k
    d=n**-1.5/8; mu=s*s*d/8
    net=n*k*log(1+4/mu)
    q=k*log(2)+c/2*log(e*n*s*s/c)
    tau=ceil(N/(8*(2*R+1)))
    a=-N/32; b=N*log(2)+tau*(R*log(N+1)+q)
    return net+max(a,b)+log(2),k
for n in (10**5,3*10**5,10**6,10**7,10**9,10**12,10**20,10**40):
    best=None
    for j in sorted({int(n*f) for f in np.linspace(.02,.5,97)}):
        for s in np.exp(np.linspace(log(1e-6),log(.5),200)):
            v,k=star(n,j,s,1000*n*n*log(n))
            if v<0 and (best is None or k>best[0]): best=(k,j,s)
    print("n=%.0e"%n, "no admissible parameters found" if best is None else "some body has w > k with k/n = %.4f (k %s n+1)"%(best[0]/n,">=" if best[0]>=n+1 else "<"))
rng=np.random.default_rng(0)
def greedy(L,y,Z,R):
    Q=np.linalg.qr(L.T)[0] if len(L) else np.zeros((len(y),0)); B=[q for q in Q.T]; m=y-Q@(Q.T@y); used=0
    while True:
        v=Z@m; i=int(v.argmax())
        if v[i]<m@m/2: return m,used
        if used==R or m@m<1e-18: return None,used
        z=Z[i]-sum((Z[i]@b)*b for b in B); z/=np.linalg.norm(z)
        for b in B: z=z-(z@b)*b
        z/=np.linalg.norm(z); B.append(z); m=m-(m@z)*z; used+=1
ok=tot=0
for t in range(200):
    n=60; L=rng.normal(size=(rng.integers(0,30),n)); y=rng.normal(size=n); y/=np.linalg.norm(y)
    Z=rng.normal(size=(150,n))+ (t%3)*y*rng.uniform(0,6); Z/=np.linalg.norm(Z,axis=1,keepdims=True)
    m,u=greedy(L,y,Z,25)
    if m is not None:
        s2=m@m; tot+=1; assert abs(y@m-s2)<1e-9 and (Z@m<=s2/2+1e-9).all() and (len(L)==0 or abs(L@m).max()<1e-8); assert u*s2*s2/4<1+1e-9
print("Lemma 2: %d successful instances consistent; steps*|m|^4/4 < 1 in all"%tot)
g=rng.normal(size=(200000,40)); g/=np.linalg.norm(g,axis=1,keepdims=True)
for c,s in ((4,.12),(8,.25),(10,.3)):
    p=((g[:,:c]**2).sum(1)<s*s).mean(); b=(e*40*s*s/c)**(c/2); print("tail c=%d s=%.2f MC %.2e <= bound %.2e"%(c,s,p,b)); assert p<=b
