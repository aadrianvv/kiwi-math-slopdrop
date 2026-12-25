"""Sanity checks (floating point, illustrative only; the proof does not use them).
1. variational constant: max of 8 I(g)(1-E(g)) for a sample profile psi, against (16 sqrt2/(3 sqrt3)) H.
2. Var(l_{1+d}-l_1) against 4 sqrt(d)/pi, the value predicted by the bracket 4 int |Z| dl.
3. ratio  Var(N)/E[4 int |Z| dl] and kurtosis of N/sqrt(4 int|Z|dl)."""
import numpy as np
rng=np.random.default_rng(1)
# 1
from scipy.optimize import minimize
n=200; t=(np.arange(n)+.5)/n
psi=np.cumsum(rng.random(n)*(rng.random(n)<.3)); psi/=psi[-1]*.7
dpsi=np.diff(np.concatenate([[0],psi]))
def neg(gp):
    g=np.cumsum(gp)/n; E=.5*np.sum(gp**2)/n
    return -8*np.sum(np.abs(g)*dpsi)*(1-E)
best=max(-minimize(neg,rng.normal(size=n)*.3+s,method='L-BFGS-B').fun for s in(.5,1,-1))
h=psi[-1]-np.concatenate([[0],psi[:-1]]); H=np.sqrt(np.mean(h**2))
print('variational: numeric %.5f  formula %.5f'%(best,16*2**.5/(3*3**.5)*H))
# 2,3
m=200000; reps=3000
for d in (1e-3,3e-4):
    a=[];q=[]
    for _ in range(reps):
        dX=rng.normal(size=m)/m**.5; dZ=rng.normal(size=m)*(d/m)**.5
        X=np.cumsum(dX); Y=X+np.cumsum(dZ)
        X0=np.concatenate([[0],X[:-1]]);Y0=np.concatenate([[0],Y[:-1]])
        sx=np.sign(X0);sy=np.sign(Y0)
        lu=abs(X[-1])-np.sum(sx*dX); lv=(abs(Y[-1])-np.sum(sy*(dX+dZ)))/(1+d)
        a.append(lv-lu)
        dl=np.where(X0*X<=0,2*np.abs(X),0.)  # discrete local time increments
        q.append(4*np.sum(np.abs(Y0-X0)*dl))
    a=np.array(a);q=np.array(q);k=q>.1*q.mean();z=a[k]/np.sqrt(q[k])
    print('d=%g var %.4f  4sqrt(d)/pi %.4f  mean bracket %.4f  normalised var %.3f kurt %.3f'%(d,a.var(),4*d**.5/np.pi,q.mean(),z.var(),np.mean(z**4)/np.mean(z**2)**2))
