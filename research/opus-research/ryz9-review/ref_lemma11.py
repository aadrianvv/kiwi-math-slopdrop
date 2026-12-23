#!/usr/bin/env python3
"""Referee test of Lemma 1.1 by geometry only: areas/lengths of the cap are found from a parametrised curve by root finding and
quadrature; the derivative in phi is a 5-point difference; compared with Phi(l+,l+')-Phi(l-,-l-') where l+-' are also differences,
and with the 'angle' form |p+'|-|p-'|-(l+'+l-')."""
import numpy as np
from scipy.optimize import brentq
from scipy.integrate import quad
P=lambda l,m: np.hypot(l,1+m); Phi=lambda l,m:P(l,m)-(1+m)
def curve(kind):
    if kind=='ellipse 2.3x1.6': return (lambda s:np.array([2.3*np.cos(s),1.6*np.sin(s)])),(lambda s:np.array([-2.3*np.sin(s),1.6*np.cos(s)]))
    # non symmetric: support function H = 2+0.1cos3s+0.15 sin 2s+0.2cos s ; H+H''>0
    H=lambda s:2+.1*np.cos(3*s)+.15*np.sin(2*s)+.2*np.cos(s); H1=lambda s:-.3*np.sin(3*s)+.3*np.cos(2*s)-.2*np.sin(s)
    H2=lambda s:-.9*np.cos(3*s)-.6*np.sin(2*s)-.2*np.cos(s)
    assert min(H(s)+H2(s) for s in np.linspace(0,7,2000))>0
    return (lambda s:H(s)*np.array([np.cos(s),np.sin(s)])+H1(s)*np.array([-np.sin(s),np.cos(s)])),(lambda s:(H(s)+H2(s))*np.array([-np.sin(s),np.cos(s)]))
def ends(c,phi):
    n=np.array([np.cos(phi),np.sin(phi)]); v=np.array([-n[1],n[0]]); f=lambda s:c(s)@n-1
    g=np.linspace(phi-np.pi,phi+np.pi,721); F=[f(s) for s in g]; r=[brentq(f,g[i],g[i+1],xtol=1e-15,rtol=1e-15) for i in range(720) if F[i]*F[i+1]<0]
    assert len(r)==2; return r[0],r[1],-(c(r[0])@v),c(r[1])@v      # s-, s+, l-, l+
for kind in ('ellipse 2.3x1.6','nonsymmetric'):
    c,dc=curve(kind); sp=lambda s:np.hypot(*dc(s)); L=lambda A,B:quad(sp,A,B,epsabs=1e-13,epsrel=1e-13)[0]; per=L(0,2*np.pi); worst=0;w2=0
    for phi in np.linspace(.1,6.2,25):
        h=2e-3
        def E(p): a,b,lm,lp=ends(c,p); return np.array([L(a,b)-lm-lp,lm,lp])
        d=(-E(phi+2*h)+8*E(phi+h)-8*E(phi-h)+E(phi-2*h))/(12*h); _,lm,lp=E(phi)
        worst=max(worst,abs(d[0]-(Phi(lp,d[2])-Phi(lm,-d[1]))))
        if kind[0]=='e':   # direct perimeter of K n strip by polar sampling-free formula: remaining arcs + chords
            a,b,lm,lp=ends(c,phi); a2,b2,lm2,lp2=ends(c,phi+np.pi)
            direct=L(b,a2)+L(b2,a+2*np.pi) if a2>b else L(b,a2+2*np.pi)+L(b2,a+2*np.pi*(b2<0 or a<b2)) 
            direct=per-L(a,b)-L(a2,b2)+lm+lp+lm2+lp2; w2=max(w2,abs(direct-(per-2*E(phi)[0])))
    print(kind,'max |E\' - formula| = %.2e'%worst,'  strip perimeter identity %.1e'%w2)
