# local minimisation of s at prescribed v (free tetrahedra; and tetrahedra kept off the origin: x3>=t>=0)
import numpy as np
from scipy.optimize import minimize
from geo import *
rng=np.random.default_rng(11)
vlo,vhi=reg(np.array([1/3]))[1][0],reg(np.array([1/3**.5]))[1][0]
def mk(x,out):
    if not out: return x.reshape(1,4,3)
    P=np.zeros((1,4,3)); P[0,:3,:2]=x[:6].reshape(3,2); P[0,:3,2]=abs(x[6]); P[0,3]=x[7:10]; P[0,3,2]=abs(x[6])+abs(x[9]); return P
def obj(x,vt,out):
    s,v=sv(mk(x,out)); return s[0]+400*(v[0]-vt)**2 if np.isfinite(s[0]+v[0]) else 50.
def dist(P): return max(np.ptp([np.linalg.norm(P[i]-P[j]) for i in range(4) for j in range(i)]),np.ptp(np.linalg.norm(P,axis=1)))
for out in (0,1):
  for frac in ([.3,.5,.7,.9,.98] if not out else [.002,.2,.5,.8]):
    vt=vlo+frac*(vhi-vlo); res=[]
    for t in range(5):
        x=rng.normal(size=12 if not out else 10)*1.8; 
        if out: x[6]*=.03
        for _ in range(3): x=minimize(obj,x,args=(vt,out),method="Nelder-Mead",options=dict(maxfev=1800,maxiter=1800,xatol=1e-9,fatol=1e-13,adaptive=True)).x
        P=mk(x,out); s,v=sv(P); st,bt=sreg_of_v(v); res.append((s[0]-st[0],dist(P[0]),v[0]))
    res.sort(); print("origin outside" if out else "free","v=%.4f"%vt,["gap %.2e dist %.0e v %.4f"%r for r in res[:3]],flush=True)
