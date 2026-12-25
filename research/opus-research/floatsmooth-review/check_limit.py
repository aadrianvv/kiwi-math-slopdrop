"""Referee's test of the limit passage (Lemma A) with a density that jumps: uniform on a body U, approximated by
H_K=1+eps|x|^2+K dist(x,U)^2, eps=1/K, beta=2+1/sqrt(K).  Prints the three integrals of (1), split in interior r<r1(1-1e-2)
and boundary layer.  Square, line through z=(a,0) crossing two opposite sides: true limit 0.  Disc: true limit 4q^2 sqrt(1-q^2).
Lens-like body: limit from the elementary formula for chords of uniform bodies."""
import numpy as np
from scipy.integrate import cumulative_simpson
def go(name,dist2,g2,phi,q,K,r1,want):
    w=np.array([np.cos(phi),np.sin(phi)]);p=np.array([-w[1],w[0]]);eps=1/K;b=2+K**-.5
    H=lambda x:1+eps*(x**2).sum(-1)+K*dist2(x)
    G=lambda x:2*eps*x+K*g2(x)
    # fine grid: graded near both ends of the chord
    c0=(r1[0]+r1[1])/2;L=(r1[0]-r1[1])/2
    wd=K**-.5
    u=np.concatenate([np.linspace(0,L-60*wd if L>60*wd else L*.5,40001)[:-1],np.linspace(L-60*wd if L>60*wd else L*.5,L+60*wd,120001)[:-1],np.geomspace(L+60*wd,L+1e5*wd,40001)])
    # odd extension about the chord's midpoint
    s=np.concatenate([-u[:0:-1],u])+c0
    X=q*w+s[:,None]*p;a=H(X);f=a**-b
    tr=lambda y,x:np.sum((y[1:]+y[:-1])/2*np.diff(x))
    c=tr(s*f,s)/tr(f,s)
    rr=np.interp  # helper
    pos=u.copy()                      # r-grid = t-grid = u
    def side(sg):
        xx=q*w+(c+sg*pos)[:,None]*p;A=H(xx);m=np.concatenate([[0],np.cumsum((pos[1:]*A[1:]**-b+pos[:-1]*A[:-1]**-b)/2*np.diff(pos))]);return xx,A,m
    xr,A,m=side(1);xt0,B0,mt=side(-1)
    ok=(m<min(m[-1],mt[-1])*(1-1e-9))&(pos>0)
    r=pos[ok];mm=m[ok];xr=xr[ok];A=A[ok];t=np.interp(mm,mt,pos)
    xt=q*w+(c-t)[:,None]*p;B=H(xt);k=B/A
    Phi=(b-1)*(r+t)-b*(r*k+t/k)+r*r/t*k**b+t*t/r*k**-b
    Dp=H(-xt)-A+(G(xr)*(xr+xt)).sum(1);Dm=H(-xr)-B+(G(xt)*(xr+xt)).sum(1)
    dens=np.array([Phi*r*A**-b,b*r*r*A**(-b-1)*Dp,b*t*t*B**(-b-1)*Dm*(r*A**-b)/(t*B**-b)])
    inn=r<L*(1-1e-2)
    T=[tr(d,r) for d in dens];I=[tr(np.where(inn,d,0),r) for d in dens]
    print(f"{name:8s} K={K:.0e}: Phi {T[0]:.5f} D+ {T[1]:.5f} D- {T[2]:.5f} | sum {sum(T):.5f} (interior part {sum(I):.5f}) | exact limit {want:.5f}")
sq=lambda x:(np.maximum(abs(x)-1,0)**2).sum(-1);gsq=lambda x:2*np.sign(x)*np.maximum(abs(x)-1,0)
di=lambda x:np.maximum(np.hypot(x[...,0],x[...,1])-1,0)**2
def gdi(x): n=np.hypot(x[...,0],x[...,1]);return (2*np.maximum(n-1,0)/n)[...,None]*x
phi=.2;a=.4;q=a*np.cos(phi)
# chord: points q w+s p with |y|=1:  y=q sin+s cos
r1=((1-q*np.sin(phi))/np.cos(phi),(-1-q*np.sin(phi))/np.cos(phi))
for K in (1e2,1e4,1e6,1e8): go("square",sq,gsq,phi,q,K,r1,0.)
h=np.sqrt(1-.16)
for K in (1e2,1e4,1e6,1e8): go("disc",di,gdi,.3,.4,K,(h,-h),4*.16*h)
# square, line crossing two ADJACENT sides (no corner): 2q(q+q'')rho with q+q''=(l/2)(cot sum)/... elementary:
phi=.7;q=1.0;w=np.array([np.cos(phi),np.sin(phi)]);p=np.array([-w[1],w[0]])
sT=(1-q*w[1])/p[1];sR=(1-q*w[0])/p[0]   # top side y=1, right side x=1
l=(sT-sR)/2
want=2*q*l*l*(w[1]/p[1]+w[0]/(-p[0]))
for K in (1e2,1e4,1e6,1e8): go("sq.adj",sq,gsq,phi,q,K,(sT,sR),want)
