"""Referee: E_0 is strictly larger than cl V_0, so points of X outside every V_s exist (least element of U_x is conv({x} u V_s), not V_s).
Witness b=(y_{e1,z}(e2)+y_{e1,z}(-e2))/2 in E_0, z=(0,0,0,0,0,1); functional F=tr_1 b + T z.b e1.  Floating-point maximisation over generators of V_0."""
import numpy as np
from scipy.optimize import minimize
ep,c,eta=.01,.8,.1; nz=lambda x:x/np.linalg.norm(x)
def Y(u,z,s):
    k=c*(s[0]**2-s[1]**2+(u[0]**2-u[1]**2)*(1-s@s)); P=np.eye(3)-np.outer(u,u); KP=np.vstack([-k*P,eta*P])
    return np.outer(z,(1-ep*s@s-ep*(s@u)**2)*u+2*ep*(s@u)*s)+KP-np.outer(z,z@KP)
e=np.eye(3); z=np.eye(6)[5]; b=(Y(e[0],z,e[1])+Y(e[0],z,-e[1]))/2; rng=np.random.default_rng(1)
for T in (5,10,20,50):
    F=lambda M:np.trace(M[:3])+T*z@M@e[0]
    m=max(-minimize(lambda x:-F(Y(nz(x[:3]),nz(x[3:]),0*e[0])),rng.normal(size=9),method='BFGS').fun for _ in range(60))
    print("T=%d F(b)=%.4f  max over V_0=%.4f  separated: %s"%(T,F(b),m,F(b)>m))
