"""Floating-point sanity check for Section 2 of PROOF.md (NOT part of the proof).
1. Checks that the child displacements add up, and that the nine Peano tiles are distinct.
2. Inside a block without folds the curve is a plain Peano curve P scaled by L.  Estimates
   one-arm cost  mean over u of (1/h) int_{h/9<|u'-u|<=h} exp(-L^2|P(u)-P(u')|^2/(4h)) du'.
   Predicted order L^-3 for large L (a drift with independent increments would give L^-2),
   so cost*L^2 should decrease and cost*L^3 should level off as L grows.
Run: python peano_check.py   (needs numpy, about 700 MB of address space)"""
import numpy as np
P=np.array([[1,1],[-1,1],[1,1],[1,-1],[-1,-1],[1,-1],[1,1],[-1,1],[1,1]])
starts=np.vstack([[0,0],np.cumsum(P,0)[:-1]])
assert (P.sum(0)==[3,3]).all()
assert len({tuple(np.minimum(s,s+d)) for s,d in zip(starts,P)})==9
N=7; pos=np.zeros((1,2)); v=np.ones((1,2))
for _ in range(N):
    d=v[:,None,:]*P[None]/3.; st=pos[:,None,:]+v[:,None,:]*starts[None]/3.
    pos=st.reshape(-1,2); v=d.reshape(-1,2)
c=pos+v/2; M=len(c); h=9.0**-2; W=int(round(h*M)); rng=np.random.default_rng(2)
print("tiles ok; points",M)
for L in (3,9,27,81):
    o=[]
    for i in rng.integers(W,M-W,1000):
        x=c[i-W:i+W+1]-c[i]; e=np.exp(-(x*x).sum(1)*L*L/(4*h)); k=W//9
        e[W-k:W+k+1]=0; o.append(e.sum()/W)
    o=np.array(o); print("L=%2d  cost*L^2=%.3f  cost*L^3=%.1f +- %.1f"%(L,o.mean()*L**2,o.mean()*L**3,o.std()/len(o)**.5*L**3),flush=True)
