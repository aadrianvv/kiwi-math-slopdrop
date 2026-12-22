"""Floating-point exploration (not a proof). d=3: linearisation of the bisecting/maximal condition at a
centrally symmetric body K0, on odd perturbations f of the radial function:
    -Lap H f = a(u) H sigma'(f),   a = A_tt/F_t at the central plane, H = hemisphere integral.
Eigenvalues mu of (-Lap H)^{-1} a H sigma' ; a non-translation kernel means mu=1. Translations give mu=1 three times.
Prints: product of (1-mu) over the rest, largest other REAL mu, error of the translation eigenvalue.
Run: python explore_spectrum_d3.py   (numpy only, about 1 s; columns are harmonic cut-offs 9 and 15)"""
import numpy as np, sys, time
from numpy.polynomial.legendre import leggauss
from math import factorial,pi
class Sph:
    def __init__(s,Lm,nth,nph):
        x,w=leggauss(nth); ph=np.arange(nph)*2*pi/nph; th=np.arccos(x)
        s.w=np.repeat(w,nph)*2*pi/nph; TH=np.repeat(th,nph); PH=np.tile(ph,nth)
        ct,st=np.cos(TH),np.sin(TH); s.x=np.stack([st*np.cos(PH),st*np.sin(PH),ct],1)
        et=np.stack([ct*np.cos(PH),ct*np.sin(PH),-st],1); ep=np.stack([-np.sin(PH),np.cos(PH),0*PH],1)
        # assoc legendre normalised, on x
        P={}
        for m in range(Lm+1):
            pmm=np.full_like(x,np.sqrt((2*m+1)/(4*pi)))
            for i in range(1,m+1): pmm=pmm*np.sqrt((2*i-1)/(2*i))*np.sqrt(1-x*x)
            P[m,m]=pmm
            if m<Lm: P[m+1,m]=np.sqrt(2*m+3)*x*pmm
            for l in range(m+2,Lm+1):
                a=np.sqrt((4*l*l-1)/(l*l-m*m)); b=np.sqrt(((l-1)**2-m*m)/(4*(l-1)**2-1)); P[l,m]=a*(x*P[l-1,m]-b*P[l-2,m])
        Y=[];G=[];s.l=[]
        for l in range(1,Lm+1,2):
            for m in range(-l,l+1):
                am=abs(m); p=P[l,am]; 
                pl1=P[l-1,am] if l-1>=am else 0*x
                dp=(l*x*p-np.sqrt((l*l-am*am)*(2*l+1)/(2*l-1))*pl1)/np.sqrt(1-x*x) # d/dtheta
                c=1. if m==0 else np.sqrt(2.)
                az=np.cos(am*ph) if m>=0 else np.sin(am*ph); daz=-am*np.sin(am*ph) if m>=0 else am*np.cos(am*ph)
                Y.append(c*np.outer(p,az).ravel()); G.append(((c*np.outer(dp,az).ravel())[:,None]*et+(c*np.outer(p/np.sqrt(1-x*x),daz).ravel())[:,None]*ep)); s.l.append(l)
        s.Y=np.array(Y); s.G=np.array(G); s.l=np.array(s.l)
        # hemisphere multiplier d=3: 2pi int_0^1 P_l
        from numpy.polynomial import legendre as Le
        h=[]
        for l in s.l:
            c=np.zeros(l+1);c[l]=1; I=Le.legint(c); h.append(2*pi*(Le.legval(1,I)-Le.legval(0,I)))
        s.h=np.array(h)
        # half sphere of directions suffices (a even)
        s.half=np.where((s.x[:,2]>1e-12))[0]
        s.anti=np.array([ (nth-1-i)*nph+(j+nph//2)%nph for i in range(nth) for j in range(nph)])
class Gauge:
    # F=(sum_i (sum_j sqrt(x^T Q_ij x))^m)^(1/m)
    def __init__(s,Q,m): s.Q,s.m=Q,m
    def __call__(s,x,u=None):
        # returns F, grad F, and u^T Hess F u
        sh=x.shape[:-1]; T=0;dT=0;hT=0; m=s.m
        for g in s.Q:
            G=0;dG=0;hG=0
            for Q in g:
                Qx=x@Q; q=np.sqrt((Qx*x).sum(-1)); G=G+q; dq=Qx/q[...,None]; dG=dG+dq
                if u is not None: hG=hG+((u@Q*u).sum(-1)-((dq*u).sum(-1))**2)/q
            T=T+G**m; dT=dT+m*(G**(m-1))[...,None]*dG
            if u is not None: hT=hT+m*(m-1)*G**(m-2)*(dG*u).sum(-1)**2+m*G**(m-1)*hG
        F=T**(1/m); dF=(T**(1/m-1)/m)[...,None]*dT
        if u is None: return F,dF
        hF=T**(1/m-1)/m*hT+(1/m)*(1/m-1)*T**(1/m-2)*(dT*u).sum(-1)**2
        return F,dF,hF
def matrix(g,S,nc=128):
    F,dF=g(S.x); rho=1/F; gr=-(dF-F[:,None]*S.x)/F[:,None]**2
    sq=np.sqrt(rho**2+(gr**2).sum(1))
    sg=(sq+rho**2/sq)*S.Y+(rho/sq)*np.einsum('kj,ikj->ik',gr,S.G)
    Sm=(S.Y*S.w)@sg.T
    hf=S.half; U=S.x[hf]; 
    e1=np.stack([-U[:,1],U[:,0],0*U[:,0]],1); e1/=np.linalg.norm(e1,axis=1)[:,None]; e2=np.cross(U,e1)
    p=np.arange(nc)*pi/nc; X=np.cos(p)[None,:,None]*e1[:,None,:]+np.sin(p)[None,:,None]*e2[:,None,:]
    F,dF,hF=g(X,U[:,None,:]); Fn=(dF*U[:,None,:]).sum(-1); 
    Att=(-(hF-F)/F+Fn**2/F**2-1).mean(1)
    gg=((dF-F[...,None]*X)**2).sum(-1)/F**4; Ft=-np.sqrt(1/F**2+gg).mean(1)
    a=np.zeros(len(S.x)); a[hf]=Att/Ft; a[S.anti[hf]]=a[hf]
    T=(S.Y*S.w*a)@S.Y.T
    M=((T*S.h)@Sm)/(S.l*(S.l+1)*S.h)[:,None]
    return M,a
def DD(g,S,**k):
    M,a=matrix(g,S,**k); mu=np.linalg.eigvals(M); i=np.argsort(abs(mu-1)); r=mu[i[3:]]
    rr=r[abs(r.imag)<1e-9].real
    return np.prod(1-r).real, rr.max() if len(rr) else np.nan, abs(mu[i[2]]-1)
if __name__=="__main__":
    A=Sph(9,20,40);B=Sph(15,32,64)
    for nm,g in (('ball',Gauge([[np.eye(3)]],2.)),('ell',Gauge([[np.diag([1,.5,2.])]],2.)),('cube',Gauge([[np.diag([1,.05,.05])],[np.diag([.05,1,.05])],[np.diag([.05,.05,1])]],6.)),('oct',Gauge([[np.diag([1,.02,.02]),np.diag([.02,1,.02]),np.diag([.02,.02,1])]],1.))):
        t=time.time(); print(nm,DD(g,A),time.time()-t,DD(g,B),time.time()-t,flush=True)
