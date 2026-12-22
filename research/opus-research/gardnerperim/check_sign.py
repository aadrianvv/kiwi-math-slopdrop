"""Floating-point sanity check (NOT part of the proof).
Mode-4 determinant det Delta_theta(c) for A_a K_theta, q_theta = 1 - theta*om^4*chi(om), a^2=1+c.
Prediction: sign det Delta = sign(Gamma-8), Gamma = 2+12*theta, for a large.
Usage: python check_sign.py"""
import numpy as np
from numpy.polynomial.legendre import leggauss
T0=2**-.5; K=44; NG=260
xg,wg=leggauss(NG); xg=(xg+1)/2; wg=wg/2
d=0.25
def body(theta):
    def f(o):
        E=np.exp(-(o/d)**4); z=(o/d)**4
        g=o**4*E; g1=E*o**3*(4-4*z); g2=E*o**2*(12-44*z+16*z*z)
        return 1-theta*g, -theta*g1, -theta*g2
    return f
def kern(f,c,s,t,e):
    """kernel k_theta * sqrt(e); e=1-s^2-t^2"""
    o=np.arcsin(t); co2=1-t*t; q,p,q2=f(o); mu=q+q2; lam=q-p*t/np.sqrt(co2); x=e/co2
    C2=(s*t)**2/((1-s*s)*co2); T4=1-8*C2+8*C2*C2
    return q*(mu*x+lam*(1-x))/(q*q+p*p*x+c*x*(q*np.sqrt(co2)-p*t)**2)**1.5*T4
def nodes(V):
    """theta-type nodes: x=cos theta=sinh(vV)/sinh(V), graded at x=1"""
    q=1-(1-xg)**2; dq=2*(1-xg)*wg
    x=np.sinh(q*V)/np.sinh(V); dx=np.cosh(q*V)*V/np.sinh(V)*dq
    om=2*np.cosh((1+q)*V/2)*np.sinh((1-xg)**2*V/2)/np.sinh(V)
    sn=np.sqrt(om*(1+x)); return x,sn,dx/sn
def nullsp(f,c):
    rc=np.sqrt(c); u0=np.arcsinh(rc*T0)
    B=lambda t: np.cos(2*np.arange(K)*np.arccos(np.clip(np.arcsinh(rc*t)/u0,0,1))[...,None])
    A=[]
    for uu in np.cos((np.arange(3*K)+.5)*np.pi/(6*K)):
        b=np.sinh(uu*u0)/rc; x,sn,dth=nodes(np.arcsinh(max(rc*b,1e-3))); t=b*sn; e=(b*x)**2
        w=kern(f,c,np.sqrt(1-b*b),t,e)*dth
        A.append((w@B(t))/np.abs(w).sum())
    U,S,Vt=np.linalg.svd(np.array(A)); N=Vt[-2:]
    # jets at 0 in u: value and second derivative
    k=2*np.arange(K); sg=(-1.)**np.arange(K); J=np.array([sg,-sg*k*k])/np.array([[1],[u0**2]])
    N=np.linalg.solve(J@N.T,np.eye(2)).T@N
    return (lambda t:B(t)@N.T),S[-3]/S[0],S[-2]/S[0]
def Delta(th,c):
    f=body(th); rc=np.sqrt(c); u0=np.arcsinh(rc*T0)
    ps,_,r0=nullsp(body(0.),c); pt,gap,r1=nullsp(f,c)
    s=np.sinh(xg*u0)/rc; ws=wg*np.cosh(xg*u0)*u0/rc; Ps=ps(s); D=np.zeros((2,2))
    for i in range(NG):
        B=np.sqrt(1-s[i]**2); th1=np.arcsin(min(1,T0/B))
        tt=th1*np.sinh(u0*xg)/np.sinh(u0); dth=th1*u0*np.cosh(u0*xg)/np.sinh(u0)*wg
        t=B*np.sin(tt); D+=ws[i]*np.outer(Ps[i],(kern(f,c,s[i],t,(B*np.cos(tt))**2)*dth)@pt(t))
    return D,gap,max(r0,r1)
if __name__=="__main__":
    for a in (10,20,40,80,160):
        for th in (0.,.25,.5,.75,1.):
            c=a*a-1.; D,g,r=Delta(th,c); 
            # scaled so that the second (Schur) term is O(1): det/(D11^2) * c^2
            print(f"a={a} theta={th} Gamma={2+12*th:.0f}  c^2*det/(D00^2)={c*c*np.linalg.det(D)/D[0,0]**2:+.4e}  residual {r:.1e} gap {g:.1e}",flush=True)
