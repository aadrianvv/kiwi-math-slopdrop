#!/usr/bin/env python3
"""Referee check 2: adversarial search on formula (3) alone.  By scaling/rotation the cutting line is x1=1.
g=max_i(c_i+|a_i x1+b_i x2|), free c_i,a_i,b_i (all even polygonal convex g), any delta.  All chord integrals in closed form
(mpmath, 30 digits, at the final minimisers; double precision during the search).
Objective S/|S|:= int (r-q')^2 g^{-b-1} d1g dr / int (r-q')^2 g^{-b-1}|d1g| dr.   A negative value would refute the theorem.
Control A: the same search without evenness.  Control B: Ball-type function (int_0^inf r g(x+r th)^-b dr)^(-1/2) (the p=2
norm) tested for convexity in th: it should fail for b<3 -- this is the threshold s=-1 of the older method."""
import numpy as np, mpmath as mp, sys
from scipy.optimize import minimize
def env(L):
    n=len(L); k=[l[1] for l in L]; i=min(range(n),key=lambda j:(k[j],-L[j][0])); r=None; out=[]
    while True:
        c=[((L[i][0]-L[j][0])/(k[j]-k[i]),-k[j],j) for j in range(n) if k[j]>k[i]+1e-13]
        if not c: out.append((i,r,None)); return out
        z,_,j=min(c)
        if r is not None and z<r: z=r
        out.append((i,r,z)); r,i=z,j
def tailm(g,K,b): return g**(1-b)/(b-1)/K, g**(2-b)/(b-1)/(b-2)/K**2
def J(L,b,one=1.):          # L: (alpha,kappa,d) with g(1,r)=max(alpha+kappa r), d = d1 g
    P=env(L)
    if L[P[0][0]][1]>=-1e-9 or L[P[-1][0]][1]<=1e-9: return None
    F=lambda i,r:L[i][0]+L[i][1]*r
    I0=I1=0*one; pcs=[]
    for i,l,h in P:
        if l is None: g,K,e,s=F(i,h),-L[i][1],h,-1
        elif h is None: g,K,e,s=F(i,l),L[i][1],l,1
        else:
            if h<=l: continue
            pcs.append((i,l,h)); r,w=nodes(F(i,l),F(i,h),l,h,one); f=(L[i][0]+L[i][1]*r)**-b; I0+=(w*f).sum(); I1+=(w*r*f).sum(); continue
        a0,a1=tailm(g,K,b); I0+=a0; I1+=e*a0+s*a1; pcs.append((i,e,s,g,K))
    z=I1/I0; S=N=0*one
    for p in pcs:
        i=p[0]; d=L[i][2]
        if len(p)==3:
            _,l,h=p; r,w=nodes(F(i,l),F(i,h),l,h,one); v=(w*(r-z)**2*(L[i][0]+L[i][1]*r)**(-b-1)).sum()
        else:
            _,e,s,g,K=p; v=(e-z)**2*g**-b/b/K+2*(e-z)*s*g**(1-b)/b/(b-1)/K**2+2*g**(2-b)/b/(b-1)/(b-2)/K**3
        S+=d*v; N+=abs(d)*v
    return S/N if N>0 else None
X,W=np.polynomial.legendre.leggauss(24); Xm=Wm=None
def nodes(g0,g1,l,h,one):
    x,w=(X,W) if isinstance(one,float) else (Xm,Wm)
    n=min(12,max(1,int(np.ceil(abs(float(np.log(float(g1/g0))))/np.log(2.5))))); 
    if n==1: e=[l,h]
    else: e=[l]+[l+(h-l)*((g0*(g1/g0)**(one*j/n)-g0)/(g1-g0)) for j in range(1,n)]+[h]
    return np.concatenate([(a+c)/2+(c-a)/2*x for a,c in zip(e[:-1],e[1:])]),np.concatenate([(c-a)/2*w for a,c in zip(e[:-1],e[1:])])
def lines(p,even,one=1.):
    p=np.asarray(p).reshape(-1,3); L=[]
    for c,a,bb in p:
        if even: L+=[(c+a,bb,a),(c-a,-bb,-a)]
        else: L+=[(c+a,bb,a)]
    return L
def val(p,b,even,one=1.):
    L=lines(p,even,one)
    # g must be positive with min normalised: g(0)>0; for the even case g(0)=max c
    c0=max(np.asarray(p).reshape(-1,3)[:,0])
    if c0<=1e-3: return None
    if not even:    # require 0 interior to conv of gradients, and g>0 everywhere (check by LP-free sampling of the envelope)
        A=np.asarray(p,float).reshape(-1,3); an=np.sort(np.arctan2(A[:,2],A[:,1])); 
        if np.diff(np.r_[an,an[0]+2*np.pi]).max()>np.pi-.05 or A[:,0].min()<=1e-3: return None
    return J(L,b,one)
def search(b,even,rng,starts,k):
    best=(9,None)
    for _ in range(starts):
        x=np.concatenate([[rng.uniform(.05,2) if (j==0 or not even) else rng.uniform(-3,2),*(rng.normal(size=2)*10**rng.uniform(-1.5,1.5))] for j in range(k)])
        f=lambda p:(lambda v:5. if v is None or v!=v else v)(val(p,b,even))
        if f(x)==5.: continue
        o=minimize(f,x,method="Nelder-Mead",options=dict(maxiter=500,xatol=1e-9,fatol=1e-12,adaptive=True))
        if o.fun<best[0]: best=(o.fun,o.x)
    return best
if __name__=="__main__":
    rng=np.random.default_rng(77); mp.mp.dps=30
    from mpmath.calculus.quadrature import GaussLegendre
    nd=GaussLegendre(mp.mp).calc_nodes(4,120); Xm=np.array([a for a,_ in nd]); Wm=np.array([c for _,c in nd])
    for b in(2.001,2.02,2.1,2.3,2.6,2.9,3.5):
        for k in(2,3,4):
            v,x=search(b,True,rng,14 if k<4 else 10,k)
            m=[mp.mpf(float(t)) for t in x]; vm=val(np.array(m,dtype=object),mp.mpf(b),True,mp.mpf(1))
            print("even  b=%.3f k=%d  min S/|S| = %+.3e  (30 digits: %s)"%(b,k,v,mp.nstr(vm,8)),flush=True)
    v,x=search(2.5,False,rng,10,4); print("CONTROL A (no evenness, b=2.5): min S/|S| = %+.4f"%v,flush=True)
    # control B
    def F(th,L,b):              # (int_0^inf r g(r th)^-b dr)^(-1/2),  g=max(c+w.x), homogeneous degree 1 in th
        ks=[(c,x*th[0]+y*th[1]) for c,x,y in L]; r=0.; i=max(range(len(ks)),key=lambda j:ks[j]); S=0.
        while True:
            c=[((ks[i][0]-q[0])/(q[1]-ks[i][1]),-q[1],j) for j,q in enumerate(ks) if q[1]>ks[i][1]+1e-13]
            c=[t for t in c if t[0]>=r-1e-12]
            if not c:
                g=ks[i][0]+ks[i][1]*r; a0,a1=tailm(g,ks[i][1],b); return (S+r*a0+a1)**-.5
            z,_,j=min(c); z=max(z,r)
            if z>r: q,w=nodes(ks[i][0]+ks[i][1]*r,ks[i][0]+ks[i][1]*z,r,z,1.); S+=(w*q*(ks[i][0]+ks[i][1]*q)**-b).sum()
            r,i=z,j
    for b in(2.1,2.5,2.9,3.0,3.3):
        def h(p,Fn=None):
            Fn=Fn or F; p=20*np.tanh(p/20)      # bounded parameters; any sign of c; g(0)>=1
            L=[(c,x,y) for c,x,y in p[:9].reshape(3,3)]+[(1.,.1,0.),(1.,-.1,0.),(1.,0.,.1),(1.,0.,-.1)]
            u,v=p[9:11],p[11:13]; u=u/np.hypot(*u); v=v/np.hypot(*v)
            A,B,C=Fn(u,L,b),Fn(v,L,b),Fn(u+v,L,b); return (A+B-C)/(A+B)
        m=(9,None)
        for _ in range(12):
            o=minimize(h,rng.normal(size=13)*4,method="Nelder-Mead",options=dict(maxiter=2500,adaptive=True))
            if o.fun<m[0]: m=(o.fun,o.x)
        def Fq(th,L,b):                      # independent evaluation, r=e^t trapezoid (step 1e-3)
            t=np.arange(-30,min(60/(b-2),250),1e-3); r=np.exp(t); g=np.max([c+(x*th[0]+y*th[1])*r for c,x,y in L],axis=0)
            return (np.exp(2*t)*g**-b).sum().__mul__(1e-3)**-.5
        print("CONTROL B (p=2 Ball-type function) b=%.1f: min of (F(u)+F(v)-F(u+v))/(F(u)+F(v)) = %+.6f (recomputed by trapezoid: %+.6f)"%(b,m[0],h(m[1],Fq)),flush=True)
