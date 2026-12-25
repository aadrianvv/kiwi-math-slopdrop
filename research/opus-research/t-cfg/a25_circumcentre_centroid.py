import numpy as np
from scipy.optimize import minimize
# polygons: integrate f^{m} and x f^m over convex polygon by fan triangulation with Gauss rule
g,w=np.polynomial.legendre.leggauss(12); g=(g+1)/2; w=w/2
A,Bb=np.meshgrid(g,g); W=np.outer(w,w)*(1)  # map (a,b)->(a, b(1-a))
def cen(P,f,m):
    p0=P[0]; num=den=0
    for i in range(1,len(P)-1):
        e1=P[i]-p0;e2=P[i+1]-p0; J=abs(e1[0]*e2[1]-e1[1]*e2[0])
        a=A;b=Bb*(1-A)
        x=p0[0]+a*e1[0]+b*e2[0];y=p0[1]+a*e1[1]+b*e2[1]
        v=W.T*0+np.outer(w,w)*(1-A)*J*np.maximum(f[0]+f[1]*x+f[2]*y,0)**m
        num+=(v*x).sum();den+=v.sum()
    return num/den
def shape(al,phi,psi,N=60):
    p1=np.array([-np.sin(al),np.cos(al)])
    th=np.linspace(-psi,phi,N); arc=np.stack([np.cos(th),np.sin(th)],1)
    return np.vstack([p1,-p1,arc])
def best(n,al):
    m=n-2; b=(0,)
    p1=np.array([-np.sin(al),np.cos(al)])
    def F(z):
        phi=np.clip(z[0],0,np.pi/2+al); psi=np.clip(z[1],0,np.pi/2-al)
        # f = tilt: zero line through p1 with direction angle z[2]; must be >=0 at -p1
        d=np.array([np.cos(z[2]),np.sin(z[2])]); c=-d@p1
        P=shape(al,phi,psi)
        if m>0 and (P@d+c).min()<-1e-9: return 1.
        return -cen(P,(c,d[0],d[1]),m)
    for z0 in ([1,min(1,np.pi/2-al),0.],[.5,.3,0.],[.3,.3,-al]):
        o=minimize(F,z0,method='Nelder-Mead',options=dict(xatol=1e-7,fatol=1e-11,maxiter=1500)); 
        if -o.fun>b[0]: b=(-o.fun,o.x)
    return b
for n in (2,3,4,6,10):
    print(n,(n-1)/(n+1))
    for al in (0,.02,.05,.1,.2,.4,.8,1.2,1.5): r=best(n,al); print('   ',al,round(r[0],7),r[1].round(4))
