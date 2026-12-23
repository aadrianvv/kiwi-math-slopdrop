"""Explicit numerical pair in R^3.  Gauges (in A^{-1}-coordinates, A=diag(1,1,a)) p_± = q_theta + eta ± f,
f=sum_j r^{4j} P_j(x(t)) cos 4j phi; unknown f and theta; equations perimeter(p_+)=perimeter(p_-) at collocation planes, amplitude of f fixed."""
import numpy as np, sys
from lin3 import Family,nodes,PI
from full3 import colloc
def basis(t,phi,n,J,b):           # returns B,B_t,B_phi with last axis (j,k)
    r=np.sqrt(1-t*t); L=np.arcsinh(b); at,ar=np.arcsinh(b*t),np.arcsinh(b*r)
    x=(at**2-ar**2)/L**2; xt=2*b*(at/np.sqrt(1+(b*t)**2)+ar*t/(r*np.sqrt(1+(b*r)**2)))/L**2
    th=np.arccos(np.clip(x,-1,1)); k=np.arange(n); T=np.cos(th[...,None]*k); sn=np.sin(th)[...,None]
    dT=np.where(sn>1e-9,k*np.sin(th[...,None]*k)/np.maximum(sn,1e-9),k*k*np.where(x[...,None]>0,1.,(-1.)**(k+1)))*xt[...,None]
    B=[];Bt=[];Bp=[]
    for j in range(J):
        rm=(r**(4*j))[...,None]; c=np.cos(4*j*phi)[...,None]; s=np.sin(4*j*phi)[...,None]
        B.append(rm*T*c); Bt.append((rm*dT-4*j*(t*r**(4*j-2) if j else 0*t)[...,None]*T)*c); Bp.append(-4*j*rm*T*s)
    return [np.concatenate(v,-1) for v in(B,Bt,Bp)]
class Circle:
    def __init__(s,a,z,phin,q=16):
        al,wt=nodes(max(a,8),0,q); al=np.concatenate([-al[::-1],al]); wt=np.concatenate([wt[::-1],wt])
        s.a=a; s.wt=2*wt; s.s=np.sqrt(1-z)[:,None]; sz=np.sqrt(z)[:,None]; s.t=sz*np.sin(al); s.t1=sz*np.cos(al)
        s.phi=phin[:,None]+np.arctan2(np.cos(al)*np.ones_like(s.s),-s.s*np.sin(al)); s.ph1=s.s/(1-s.t**2)
def length(C,q,q1,jac=False):     # |A(q w'-q' w)|/q^2 and its partial derivatives in q,q'
    c=C.a**2-1; v=q*C.t1-q1*C.t; N=np.sqrt(q*q+q1*q1+c*v*v); g=N/q**2; val=(g*C.wt).sum(1)
    if not jac: return val
    return val,((q+c*v*C.t1)/N/q**2-2*N/q**3)*C.wt,((q1-c*v*C.t)/N/q**2)*C.wt
def base(th,beta,t):              # q_theta and dq/dt
    at=np.abs(t); w=np.maximum(np.arcsin(at),1e-12); F=Family(1.,th,beta,2); q,p,_=F.qp(w); return q,p*np.sign(t)/np.sqrt(1-t*t)
def eta(amp,t,phi):               # fixed smooth symmetry breaking term amp*r^4 exp(-(t/.2)^2) cos4phi
    r2=1-t*t; g=amp*r2**2*np.exp(-(t/.2)**2); return g*np.cos(4*phi),(-4*t/r2-2*t/.04)*g*np.cos(4*phi),-4*g*np.sin(4*phi)
def gauge(par,co,sign,t,phi):
    a,beta,th,amp,n,J,b=par; q,qt=base(th,beta,t); e=eta(amp,t,phi); B=basis(np.abs(t),phi,n,J,b); sg=np.sign(t)
    return q+e[0]+sign*(B[0]@co), qt+e[1]+sign*sg*(B[1]@co), e[2]+sign*(B[2]@co)
def solve(a,beta,th,amp,s0,n,J,co=None,b=None,q=16,verbose=True,iters=12):
    b=b or a; nz=int(1.5*n); z=colloc(nz,b); pn=(np.arange(J)+.5)*PI/4/J; Z,PH=[v.ravel() for v in np.meshgrid(z,pn,indexing='ij')]
    C=Circle(a,Z,PH,q); B=basis(np.abs(C.t),C.phi,n,J,b); sg=np.sign(C.t)[...,None]; B0=B[0]; B1=(sg*B[1])*C.t1[...,None]+B[2]*C.ph1[...,None]; del B
    e=eta(amp,C.t,C.phi); e1=e[1]*C.t1+e[2]*C.ph1
    # projection of the equations on cos 4j phi, scaled by z^{-2j}
    cs=np.array([[np.cos(4*j*p) for p in pn] for j in range(J)])*2/J; cs[0]/=2; P=np.zeros((nz*J,nz*J))
    for i in range(nz):
        for j in range(J): P[j*nz+i,i*J:(i+1)*J]=cs[j]*min(((z[i]+1/b**2)/z[i])**(2*j),30.)   # capped weights: larger ones amplify roundoff
    nrm=basis(np.array([0.]),np.array([0.]),n,J,b)[0][0]*np.repeat(np.arange(J)==1,n)    # mode-4 part of f at the equator
    def lin(th):
        q,qt=base(th,beta,C.t); q0=q+e[0]; q1=qt*C.t1+e1; _,d0,d1=length(C,q0,q1,True); return np.einsum('ij,ijk->ik',d0,B0)+np.einsum('ij,ijk->ik',d1,B1)
    if co is None:
        M=P@lin(th); M=np.vstack([M,nrm*np.abs(M).max()]); rhs=np.zeros(nz*J+1); rhs[-1]=s0*np.abs(M[:-1]).max(); co=np.linalg.lstsq(M,rhs,rcond=None)[0]
    for it in range(iters):
        q,qt=base(th,beta,C.t); q0=q+e[0]; q1=qt*C.t1+e1; f,f1=B0@co,B1@co
        vp,p0,p1=length(C,q0+f,q1+f1,True); vm,m0,m1=length(C,q0-f,q1-f1,True); E=(vp-vm)/2
        Jc=(np.einsum('ij,ijk->ik',p0+m0,B0)+np.einsum('ij,ijk->ik',p1+m1,B1))/2; g,gt=base(1,beta,C.t); g=g-1
        dth=((p0-m0)*g+(p1-m1)*gt*C.t1).sum(1)/2
        M=np.zeros((nz*J+1,n*J+1)); M[:-1,:-1]=P@Jc; M[:-1,-1]=P@dth; M[-1,:-1]=nrm*1e3; R=np.append(P@E,1e3*(nrm@co-s0))
        D=np.abs(M).max(0)+1e-300; d=np.linalg.lstsq(M/D,R,rcond=1e-14)[0]/D; co=co-d[:-1]; th=th-d[-1]
        if verbose: print('   it',it,'max|dL|=%.2e'%np.abs(2*E).max(),'theta=%.8f'%th,'step %.1e'%np.abs(B0[::7]@d[:-1]).max(),flush=True)
        if np.abs(B0[::7]@d[:-1]).max()<1e-13 or not np.isfinite(th): break
    return (a,beta,th,amp,n,J,b),co
