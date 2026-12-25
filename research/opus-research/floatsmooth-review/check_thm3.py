"""Theorem 3, bounded support: uniform measure on a strictly convex body with corners (lens: two unit discs centred (+-c,0)), and a control
(stadium-type body: C^1 boundary, NOT strictly convex).  q from half-plane areas (exact polygon clipping of a fine inscribed polygon),
q+q'' by second differences."""
import numpy as np
from scipy.optimize import brentq
def area_right(P,w,t):
    d=P@w-t;Q=[]
    n=len(P);e=np.roll(P,-1,0);de=np.roll(d,-1)
    keep=d>0;cr=(d>0)!=(de>0)
    pts=[]
    idx=np.where(keep|cr)[0]
    for i in idx:
        if keep[i]: pts.append(P[i])
        if cr[i]: pts.append(P[i]+(e[i]-P[i])*d[i]/(d[i]-de[i]))
    if len(pts)<3: return 0.
    A=np.array(pts);B=np.roll(A,-1,0);return abs(np.sum(A[:,0]*B[:,1]-A[:,1]*B[:,0]))/2
def curv(P,delta,phis,h=.02):
    A=area_right(P,np.array([1.,0]),-1e3)
    def q(f):
        w=np.array([np.cos(f),np.sin(f)]);return brentq(lambda t:area_right(P,w,t)-delta*A,0,3,xtol=1e-14)
    return np.array([(q(f+h)-2*np.cos(h)*q(f)+q(f-h))/(2-2*np.cos(h)) for f in phis])
c=.3;th=np.arccos(c);s=np.linspace(-th,th,3001)[:-1]
arc=np.c_[np.cos(s)-c,np.sin(s)];lens=np.r_[arc,-arc]
ph=np.linspace(0,np.pi/2,41)
for d in (.45,.25,.05): print("lens    delta=%.2f min(q+q'')=%.4f"%(d,curv(lens,d,ph).min()))
r=.5;st=[]
for cx,cy,a0 in((1,1,0),(-1,1,np.pi/2),(-1,-1,np.pi),(1,-1,3*np.pi/2)):
    a=np.linspace(a0,a0+np.pi/2,1001);st.append(np.c_[cx+r*np.cos(a),cy+r*np.sin(a)])
st=np.vstack(st)
for d in (.45,.25,.05):
    k=curv(st,d,ph,.01);print("rounded square (C^1 body) delta=%.2f min(q+q'')=%.1e at phi=%.2f"%(d,k.min(),ph[k.argmin()]))
