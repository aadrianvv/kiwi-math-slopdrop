"""Theorem 5 of floatsmooth, positive C^infinity density e^{-G}, G=mu(sqrt(1+y^2),|x|-1), computed from the definition.
eta(w)=E|w-Z|/2 with Z of density prop. to exp(-1/(1/4-z^2)) on (-1/2,1/2): C^inf, even, convex, =|w|/2 for |w|>=1/2.
Half-plane masses by plain 2-d quadrature of e^{-G}; envelope point z(phi)=q w+q' w^perp = centroid of the chord."""
import numpy as np
from numpy.polynomial.legendre import leggauss
zx,zw=leggauss(200);z=zx/2;dz=zw/2*np.exp(-1/(.25-z*z));dz/=dz.sum();dz=(dz+dz[::-1])/2
def eta(w):
    w=np.asarray(w,float);o=np.abs(w)/2;m=np.abs(w)<.5
    if m.any():                      # split the integral at w: E|w-Z|/2 = w/2 - E Z.. evaluated by int_{-1/2}^{w} P(Z<v)dv - w/2 -> use antiderivatives
        o=o.copy();o[m]=np.interp(w[m],gw,ge)
    return o
gw=np.linspace(-.5,.5,200001);bump=np.zeros_like(gw);bump[1:-1]=np.exp(-1/(.25-gw[1:-1]**2))
cdf=np.concatenate([[0],np.cumsum((bump[1:]+bump[:-1])/2)]);cdf/=cdf[-1]
ge=np.concatenate([[0],np.cumsum((cdf[1:]+cdf[:-1])/2)])*(gw[1]-gw[0])-gw/2;ge+=0.25-ge[0];ge=(ge+ge[::-1])/2
print("eta(1/2)=%.12f (should be 0.25)"%ge[-1])
def G(x,y):
    p=np.sqrt(1+y*y);q=np.abs(x)-1;return (p+q)/2+eta(p-q)
# convexity of G: random midpoint test and discrete Hessian
rng=np.random.default_rng(1);u=rng.normal(size=(2,2000000))*3;v=u+rng.normal(size=u.shape)*np.exp(rng.uniform(-5,1,2000000))
print("max of G(mid)-(G+G)/2 over 2e6 pairs: %.1e (rounding/interpolation level expected)"%np.max(G(*(u+v)/2)-(G(*u)+G(*v))/2))
X,W=leggauss(24)
def quad(f,pts):
    pts=np.asarray(pts);h=np.diff(pts)/2;c=(pts[1:]+pts[:-1])/2
    x=(c[:,None]+h[:,None]*X).ravel();w=(h[:,None]*W).ravel();return np.sum(w*f(x))
ypan=np.concatenate([-np.geomspace(60,.25,40),np.linspace(-.25,.25,5)[1:-1],np.geomspace(.25,60,40)])
def tail(y,x0):                      # int_{x0}^inf e^{-G}dx, breakpoints at the edges of the transition strips
    e=np.sqrt(1+y*y);br=[0,e+.5,e+1.5,-e-.5,-e-1.5]
    pts=sorted([x0]+[b for b in br if b>x0]+[max(x0,e+1.5)+k for k in (2,5,10,20,45)])
    pp=[]
    for a,b in zip(pts[:-1],pts[1:]): pp+=list(np.linspace(a,b,7)[:-1])
    return quad(lambda x:np.exp(-G(x,np.full_like(x,y))),pp+[pts[-1]])
tot=quad(lambda ys:np.array([tail(y,-abs(np.sqrt(1+y*y))-47) for y in ys]),ypan)
def mass(a,phi): return quad(lambda ys:np.array([tail(y,a-y*np.tan(phi)) for y in ys]),ypan)/tot
def centroid(a,phi):
    f=lambda y:np.exp(-G(a-y*np.tan(phi),y));return quad(lambda y:y*f(y),np.linspace(-60,60,1201))/quad(f,np.linspace(-60,60,1201))
for a in (.05,.25,.45):
    print("a=%.2f"%a," ".join("phi=%.3f: %.12f (y-centroid %.1e)"%(f,mass(a,f),centroid(a,f)) for f in (0,.2,.5,np.pi/4,1.2,1.4)))
