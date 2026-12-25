"""Floating-point sanity checks, not part of the proof.  python sanity.py"""
import numpy as np
from scipy.spatial import ConvexHull
from itertools import permutations
rng=np.random.default_rng(0)
# inequality (L) on random concave nonincreasing profiles
best=0
for it in range(20000):
    m=rng.choice([1,1.3,2,3,5,9,20]); t=np.linspace(0,1,1501); k=rng.integers(1,4)
    s=rng.uniform(0,1,k)*(rng.random(k)>.3); c=rng.dirichlet(np.ones(k+1))[:k]*rng.choice([1,1,.999,.5])
    phi=1-sum(ci*np.maximum(t-si,0)/(1-si) for ci,si in zip(c,s))
    I=lambda f: np.trapezoid(f,t)
    best=max(best,3*I(t*t*phi**m)*I(phi**(m+2))**m/I(phi**m)**(m+3))
print("largest value of (L) ratio on 20000 random profiles: %.6f (bound 1)"%best)
def L(P):
    n=P.shape[1]; h=ConvexHull(P); V=0; M=np.zeros((n,n)); from math import factorial
    for s in h.simplices:
        T=P[s]; v=abs(np.linalg.det(T))/factorial(n); V+=v; S=T.sum(0); M+=v*(T.T@T+np.outer(S,S))/((n+1)*(n+2))
    return (np.linalg.det(M/V)/V**2)**(1/(2*n))*12**.5
for n in (3,4):
    r=[]
    for it in range(60 if n==3 else 8):
        X=np.abs(rng.normal(size=(rng.integers(1,4),n)))**rng.choice([.3,1,2])
        pts=[]
        for x in X:
            for q in permutations(range(n)):
                for e in np.ndindex(*(2,)*n): pts.append(x[list(q)]*(1-2*np.array(e)))
        r.append(L(np.unique(np.round(np.array(pts),9),axis=0)))
    print("n=%d, random 1-symmetric polytopes: largest L_K/L_cube = %.6f"%(n,max(r)))
r=[]
for it in range(300):
    n=rng.choice([4,5,6,7]); X=rng.normal(size=(rng.integers(1,5),3)); a=2*np.pi/n; R=np.array([[np.cos(a),-np.sin(a),0],[np.sin(a),np.cos(a),0],[0,0,1]])
    pts=[s*np.linalg.matrix_power(R,k)@x for x in X for k in range(n) for s in (1,-1)]
    r.append(L(np.array(pts)))
print("n-fold rotation (n=4..7) and centre in R^3: largest L_K/L_cube = %.6f"%max(r))
