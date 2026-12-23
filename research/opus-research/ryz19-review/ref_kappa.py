"""Own check of Lemma 8 (all n>=3 incl. non-integer lambda irrelevant), straight from definitions (3.4),(e0):
perturb the meridian to first order, compute l_+ mean by exact trig evaluation + finite differences in eps."""
import numpy as np
a=0.8371  # arbitrary angle; formula does not need resonance
N=512; X=2*np.pi*np.arange(N)/N
def mean_lplus(n,m,eps,B):
    # gamma = gamma* + eps(cos(mu) N* + B sin(mu) T*), h = cos a.
    f=lambda u:np.cos(m*u); w=lambda u:B*np.sin(m*u)
    gx=lambda u:np.cos(u)*(1+eps*f(u))-eps*w(u)*np.sin(u)
    gy=lambda u:np.sin(u)*(1+eps*f(u))+eps*w(u)*np.cos(u)
    def fr(x):
        dx=gx(x+a)-gx(x-a); dy=gy(x+a)-gy(x-a); L=np.hypot(dx,dy); n1=dy/L; n2=-dx/L
        return n1,n2,n1*gx(x+a)+n2*gy(x+a)
    def logb(x,u):   # u-only factors omitted, they do not enter d_x
        n1,n2,q=fr(x)
        e=lambda v:(n1*gx(v)+n2*gy(v)-q)/(np.cos(v-x)-np.cos(a))
        return (n-3)*np.log(np.sin(x)/n2)+(n-4)/2*(np.log(e(u))+np.log(e(-u)))
    return logb
def lp(n,m,eps,B):
    lb=mean_lplus(n,m,eps,B)
    # d_x log b (x,u) at u=x+a+s, averaged over small +-s to avoid the removable 0/0 (Richardson in s and the x-step d)
    x=X+0.00317
    def D(s,d): 
        u=x+a+s
        return np.mean((8*(lb(x+d,u)-lb(x-d,u))-(lb(x+2*d,u)-lb(x-2*d,u)))/(12*d))
    def E(s): return .5*(D(s,4e-3)+D(-s,4e-3))
    s=.03; return (E(2*s)-20/ 5*E(s)*1)/(-3)     # O(s^4)
for n in (3,5,6,9):
    lam=(n-2)/2
    for m in (2,4,8):
        B=np.cos(a)/np.sin(a)*np.cos(m*a)/np.sin(m*a); e=1e-4
        dk=-lam*(lp(n,m,e,B)-lp(n,m,-e,B))/(2*e)
        print(n,m,'numerical Dkappa',round(dk,6),' formula',round(-.25*lam*(n-4)/np.tan(a)*m,6))
