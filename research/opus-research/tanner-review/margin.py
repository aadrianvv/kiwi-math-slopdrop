import numpy as np
from scipy.optimize import brentq,minimize_scalar
from geo import *; from cell import par,cellint
ang=np.array([0,2*PI/3,4*PI/3]); R3=np.stack([np.cos(ang),np.sin(ang)],1)
def j(K):  # max_b v(T_b)-s(T_b)/K, by brute maximisation (independent of the critical-point formulas)
    r=minimize_scalar(lambda b:-(lambda s,v:v[0]-s[0]/K)(*reg(b)),bounds=(.3333,.58),method="bounded",options=dict(xatol=1e-12)); return -r.fun
def mu(K):  # brute sup over b and regular triangle circumradius R of  int(-G)/K = V - S/K
    f=lambda b,R:cellint(np.array([b]),(R3*R)[None],K,0.)[0]/K
    from scipy.optimize import minimize
    r=minimize(lambda x:-f(x[0],x[1]) if 0<x[0]<1 and x[1]>0 else 9,[.577,1.42],method="Nelder-Mead",options=dict(xatol=1e-10,fatol=1e-14,maxiter=2000)); return -r.fun
for K in [.01,.05,.1,.3,.6,1,1.4,1.8,2.2,2.6,2.95]:
    best=0
    for t in np.r_[np.linspace(0,.3,31)]:
        a=(1-t)**.5*(1+t)**-1.5; r3=(1-t*t)**1.5; Kp=1/min(1/K,a*(1/K-(1-t)/3)+1/3)
        m=mu(Kp) if Kp<=2 else 2*PI*(1/(9*3**.5)+max(0,1/3-1/Kp)); x=min(3*r3*m,2*PI/3*r3)/j(K)
        if x>best: best=x;bt=t
    print("kappa=%.2f max ratio %.5f at t=%.2f  j=%.6f"%(K,best,bt,j(K)),flush=True)
print("limit kappa->0:", .5/(8*3**.5/27))
