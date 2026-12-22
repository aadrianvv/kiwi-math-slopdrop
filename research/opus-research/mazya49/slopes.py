import numpy as np
from scipy.optimize import brentq
pi=np.pi
xg,wg=np.polynomial.legendre.leggauss(200)
def J(s,a,b,A):
    if b<=a: return 0.0
    y=(a+b)/2+(b-a)/2*xg; d=1+s*A(y)
    if d.min()<=0: return np.inf
    return (b-a)/2*np.dot(wg,1/d)
def slopes(m,psi,a,b,target,sgn):
    """all s with sign sgn, 1+sA>0 on [a,b], int=target"""
    A=lambda y:m+np.cos(2*(y-psi))
    if b<=a: return []
    y=np.linspace(a,b,4001); Ay=A(y)
    mn,mx=Ay.min(),Ay.max()
    lim = (-1/mn if mn<0 else 5000.) if sgn>0 else (1/mx if mx>0 else 5000.)
    g=np.sort(np.concatenate([np.linspace(1e-6,lim*(1-1e-7),400),np.geomspace(1e-3,lim*(1-1e-7),200)]))*sgn
    v=np.array([J(s,a,b,A) for s in g])-target
    r=[]
    for i in range(len(g)-1):
        if np.isfinite(v[i]) and np.isfinite(v[i+1]) and v[i]*v[i+1]<0:
            r.append(brentq(lambda s:J(s,a,b,A)-target,g[i],g[i+1]))
    return r
if __name__=="__main__":
    n=0
    for om in np.arange(1,17)*pi/8:
      for m in (-.8,-.5,-.2,0,.2,.5,.8):
        for psi in np.arange(0,8)*pi/8+0.05:
          # A zero with A'>0: cos(2(y-psi))=-m , A'=-2 sin>0 -> 2(y-psi)=-arccos(-m)
          y0=psi-np.arccos(-m)/2
          for k in range(-3,6):
            th=y0+k*pi-pi/2
            if not (0.02<th<om-0.02): continue
            L=slopes(m,psi,0,th+pi/2,th,-1)+slopes(m,psi,0,th-pi/2,th,1)
            R=slopes(m,psi,th-pi/2,om,om-th,1)+slopes(m,psi,th+pi/2,om,om-th,-1)
            for a in L:
              for b in R:
                if b>a: n+=1; print("om/pi=%.3f m=%.1f psi=%.3f th0=%.3f s1=%.4f s2=%.4f"%(om/pi,m,psi,th,a,b))
    print(n)
