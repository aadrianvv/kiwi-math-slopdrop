# Lock-and-key spine for the ratio E_f(marginal)/J(theta).
# Gamma: spine s_0,s_1,..., side vertices c_{i+1} (infinitely many copies) below s_i.   B: spine y_i, side cell z_i of
# conditional weight alpha that has almost no continuation.  theta puts mass eps*nu_i on (c_{i+1}, z_i), the rest goes on.
import sys; sys.argv=[sys.argv[0]]+sys.argv[1:]
import numpy as np
np.seterr(all="ignore")
def closed(L,eps,al):
    nu=type(eps)(1);E=J=0
    for i in range(L):
        lamy=(1-al)**i; F=1/((1-al)**max(i-1,0)) ; z=al*(1-al)**(i-1) if i else 1
        E+=F*(nu**2-(nu*(1-eps))**2); J+=(nu*eps)**2/z + (2*nu**2*eps*(1-eps) if i==0 else 0); nu*=1-eps
    return (E+nu**2/(1-al)**(L-1))/(J+nu**2/(1-al)**L)
from scipy.optimize import minimize_scalar
if __name__=="__main__":
    for L in (5,20,100,1000,10000,100000):
        b=max((closed(L,e,min(.9,k*e)),e,k) for e in np.geomspace(3/L/10,.3,12) for k in (1.5,1.8,2,2.2,2.5))
        print(L,"E/J = %.4f eps=%.2g alpha/eps=%.2g"%b)
    from fractions import Fraction as Fr       # exact rational instances (limit of infinitely many side copies)
    for L,e,a in ((5,Fr(17,100),Fr(1,4)),(20,Fr(13,100),Fr(23,100)),(100,Fr(17,200),Fr(3,20))): print("exact L=%d: E/J = %.6f"%(L,float(closed(L,e,a))))
