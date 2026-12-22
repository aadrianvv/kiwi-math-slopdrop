#!/usr/bin/env python3
"""Floating-point search for the largest perimeter, excess E, and E/needed over closed chains (EVIDENCE ONLY).
usage: search_max.py thickness seed n starts.   L is printed relative to the regular triangle."""
import numpy as np, sys
from scipy.optimize import minimize, least_squares
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0)
w=float(sys.argv[1]); n=int(sys.argv[3]) if len(sys.argv)>3 else 5
def s_of(ph): return .5*np.arcsin(np.clip(np.sin(w)*np.tan(ph/2)**2,-1,1))
def F(ph): return 2*np.arctan(np.sqrt(np.tan(w/2)*np.tan(s_of(ph))))
def Z(a): c,s=np.cos(a),np.sin(a); return np.array([[c,-s,0],[s,c,0],[0,0,1]])
def X(a): c,s=np.cos(a),np.sin(a); return np.array([[c,0,s],[0,1,0],[-s,0,c]]) # moves e3 toward e1 by a
def frames(ph):
    G=np.eye(3); o=[]
    s=s_of(ph)
    for j in range(len(ph)):
        sg=(-1)**j
        G1=G@X(sg*s[j]); o.append(G1[:,2]); G=G1@Z(ph[j])@X(sg*s[j])
    return G,np.array(o)
T=Z(np.pi)
def clos(ph):
    G,_=frames(ph); D=T.T@G
    return np.array([D[2,1]-D[1,2],D[0,2]-D[2,0],D[1,0]-D[0,1]])/2
Ps=np.pi/3
def L(ph): return 2*F(ph).sum()
def q(M): return 1-F(M)*Ps/(M*F(Ps))
if __name__=="__main__":
    Lt=6*F(Ps); best=0; bestE=0; bq=0
    res=[]
    for tr in range(int(sys.argv[4]) if len(sys.argv)>4 else 60):
        ph0=rng.dirichlet(np.ones(n)*rng.choice([.3,1,3]))*np.pi; ph0=np.clip(ph0,1e-4,1.0)
        for name,obj in (("L",lambda p:-L(p)),("E",lambda p:-(p.sum()-np.pi)),("ratio",lambda p:-(p.sum()-np.pi)/p.sum()/q(max(p.max(),1e-3)) if p.max()<Ps-1e-3 else 0.)):
            try:r=minimize(obj,ph0,method="SLSQP",bounds=[(1e-7,1.3)]*n,constraints={"type":"eq","fun":clos},options=dict(maxiter=300,ftol=1e-12))
            except Exception: continue
            if np.abs(clos(r.x)).max()<1e-8 and r.x.sum()<4 and np.trace(T.T@frames(r.x)[0])>2.9: res.append((name,-r.fun/(Lt if name=="L" else 1),np.round(r.x,4),r.x.sum()-np.pi,L(r.x)/Lt))
    for nm in ("L","E","ratio"):
        R=sorted([r for r in res if r[0]==nm],key=lambda r:-r[1])[:6]
        for r in R: print(r)
