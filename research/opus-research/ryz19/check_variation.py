"""Floating-point check of Lemma 5 (not used in the proof) at a generic non-symmetric meridian, with E=0 (only the volume part of V)."""
import numpy as np
from scipy.special import gamma
from check_kernel import Body,section,Tpsi
B=Body([1,.01,.02,.03,-.01],[0,.02,.01,-.01])
psi=lambda u:np.cos(3*u)+.5*np.cos(2*u)+.2
w=lambda u:.7*np.sin(u)-.4*np.sin(3*u)
def Nrm(u):
    gp=B.g(u,1);return np.array([gp[1],-gp[0]])/np.sqrt((gp**2).sum(0))
def fit(eps):
    N=256;u=2*np.pi*np.arange(N)/N;g=B.g(u)+eps*(psi(u)*Nrm(u)+w(u)*B.g(u,1))
    r=g[0]*np.cos(u)+g[1]*np.sin(u);t=-g[0]*np.sin(u)+g[1]*np.cos(u);K=60
    return Body([r.mean()]+[2*np.mean(r*np.cos(k*u)) for k in range(1,K)],[0]+[2*np.mean(t*np.sin(k*u)) for k in range(1,K)])
for n in (3,5):
    a=np.arccos(np.sqrt(3/(n+2)));m0=2*np.pi**((n-1)/2)/gamma((n-1)/2)*np.sin(a)**(n-3)
    def data(b,x):
        nn,q,e,l,tp,tm=b.chord(x,a);th=np.arctan2(nn[1],nn[0]);return th,float(q),float(l),float(tp),float(tm),nn
    A=lambda b,x:section(b,n,data(b,x)[0],data(b,x)[1])/m0
    for x in (.4,1.3,2.3):
        h=1e-4;th,q,l,tp,tm,nn=data(B,x)
        thp=(data(B,x+h)[0]-data(B,x-h)[0])/(2*h);Hp=(data(B,x+h)[1]-data(B,x-h)[1])/(2*h);Vp=(A(B,x+h)-A(B,x-h))/(2*h)
        Aq=(section(B,n,th,q+h)-section(B,n,th,q-h))/(2*h)/m0
        P,M=x+a,x-a;zeta=(tp*nn@Nrm(M)*psi(M)-tm*nn@Nrm(P)*psi(P))/l
        dH=zeta+thp*tp*tm/l*(w(P)-w(M))+Hp*(tp*w(M)-tm*w(P))/l
        dg=lambda u:psi(u)*Nrm(u)+w(u)*B.g(u,1);dth=-(nn@dg(P)-nn@dg(M))/l
        dV=Tpsi(B,psi,x,a,n)+Aq*dH+(Vp-Aq*Hp)*dth/thp
        bp,bm=fit(h),fit(-h)
        print("n",n,"x",x,"dH: %.8f formula %.8f"%((data(bp,x)[1]-data(bm,x)[1])/(2*h),dH)," dV: %.7f formula %.7f"%((A(bp,x)-A(bm,x))/(2*h),dV))
