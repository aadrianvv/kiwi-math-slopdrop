"""NUMERICAL EVIDENCE ONLY. n=3 (or argv): Newton for a non-symmetric body of revolution with A(xi)=A(-xi) at distance t=sqrt(3/(n+2)).
Radial function R=1+sigma+eps*Z_3+sum_{l odd !=3} r_l Z_l. Then an independent check with adaptive quadrature."""
import sys,numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import gamma
from scipy.integrate import quad
from scipy.optimize import brentq
from check_operator import Z,section
n=int(sys.argv[1]) if len(sys.argv)>1 else 3; eps=float(sys.argv[2]) if len(sys.argv)>2 else .03
lam=(n-2)/2;h=np.sqrt(3/(n+2));odd=[l for l in range(1,28,2)]
nx,nw=leggauss(40);th=np.arccos(nx[nx>0])
def rad(p):
    c={l:v for l,v in zip([l for l in odd if l!=3],p[1:])};c[3]=eps
    return lambda a:1+p[0]+sum(v*Z(l,lam,np.cos(a)) for l,v in c.items())
W=nw[nx>0]*(1-nx[nx>0]**2)**(lam-.5)
def F(p):
    R=rad(p);d=np.array([section(n,R,t,h)-section(n,R,t+np.pi,h) for t in th])
    return np.array([np.sum(W*d*Z(l,lam,np.cos(th)))/np.sum(W*Z(l,lam,np.cos(th))**2) for l in odd])
p=np.zeros(len(odd))
for it in range(7):
    f=F(p);print(it,"max odd coefficient of section function %.2e"%abs(f).max())
    if abs(f).max()<1e-13:break
    if it<5:
        J=np.array([(F(p+1e-5*e)-F(p-1e-5*e))/2e-5 for e in np.eye(len(p))]).T
    p=p-np.linalg.solve(J,f)
R=rad(p);print("sigma=%.10f"%p[0],"r_l:",dict(zip([l for l in odd if l!=3],np.round(p[1:],10))))
a=np.linspace(0,np.pi,2001);r=R(a);r1=np.gradient(r,a,edge_order=2);r2=np.gradient(r1,a,edge_order=2)
print("min R %.4f > t=%.4f; min curvature numerator %.4f"%(r.min(),h,(r**2+2*r1**2-r*r2)[5:-5].min()))
def Aind(t):  # independent: profile Y(z) and integral over the chord
    nu=np.array([np.cos(t),np.sin(t)]);e=np.array([-np.sin(t),np.cos(t)])
    G=lambda s:np.hypot(*(h*nu+s*e))-R(np.arctan2(abs((h*nu+s*e)[1]),(h*nu+s*e)[0]))
    s1=brentq(G,0,2,xtol=1e-15);s0=brentq(G,-2,0,xtol=1e-15)
    def g(ph):
        s=(s0+s1)/2-(s1-s0)/2*np.cos(ph);z=h*nu[0]+s*e[0];y=h*nu[1]+s*e[1]
        A=brentq(lambda u:R(u)*np.cos(u)-z,0,np.pi,xtol=1e-15);Y=R(A)*np.sin(A)
        return max(Y*Y-y*y,0)**((n-2)/2)*(s1-s0)/2*np.sin(ph)
    return np.pi**((n-2)/2)/gamma(n/2)*quad(g,0,np.pi,epsabs=1e-12,epsrel=1e-12,limit=200)[0]
for t in (.1,.5,.9,1.3,1.5):
    x,y=Aind(t),Aind(t+np.pi);print("angle %.1f A(+t)=%.12f A(-t)=%.12f diff %.1e"%(t,x,y,x-y))
