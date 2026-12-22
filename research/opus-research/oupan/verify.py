#!/usr/bin/env python3
"""Checks for PROOF.md (constant k-width area minimum).
Part A: exact symbolic identities (sympy).  Part B: floating-point tests of the formulas and
inequalities on random data.  Part C: independent heuristic search (iterated linear programming)
in the discretised problem.  B and C are sanity checks only; the proof does not use them."""
import numpy as np, sympy as sp, sys
rng=np.random.default_rng(12345); ok=True
def rep(name,c):
    global ok; ok&=bool(c); print(("PASS " if c else "FAIL ")+name)
# ---------- A. symbolic
r,s,t=sp.symbols('r s t',positive=True)
d1,d2,d3=1+s+r*s,1+t+s*t,1+r+t*r
rep("A1 hexagon identity 1-Sum=(rst-1)^2/prod",sp.simplify(1-s/d1-t/d2-r/d3-(r*s*t-1)**2/(d1*d2*d3))==0)
def trig0(expr,vs):   # Laurent-polynomial zero test of a trigonometric polynomial
    zs=[sp.Symbol('z%d'%i) for i in range(len(vs))]
    e=sp.expand(sp.expand_trig(expr))
    for v,z in zip(vs,zs): e=e.subs({sp.sin(v):(z-1/z)/(2*sp.I),sp.cos(v):(z+1/z)/2})
    return sp.expand(e)==0
x,y,a=sp.symbols('x y a',real=True); S,Co=sp.sin,sp.cos
X,Y,A,U,V,Z=S(x),S(y),S(a),S(a+x),S(a+y),S(a+x+y); sig=S(x+y)
# S-formula: points 0,2x,2x+2a,2x+2a+2y ; mu_i alternating products
p=[0,2*x,2*x+2*a,2*x+2*a+2*y]; mu=[A*Y*V,-U*Y*Z,X*V*Z,-X*A*U]
rep("A2 sum mu=0",trig0(sum(mu),[x,y,a]))
rep("A3 sum mu cos=0, sum mu sin=0",trig0(sum(m*Co(q) for m,q in zip(mu,p)),[x,y,a]) and trig0(sum(m*S(q) for m,q in zip(mu,p)),[x,y,a]))
rep("A4 S=-2 X A Y U V Z sin(x+y)",trig0(sum(S(p[j]-p[i])*mu[i]*mu[j] for i in range(4) for j in range(i+1,4))+2*X*A*Y*U*V*Z*sig,[x,y,a]))
R=(U*Co(y)+V*Co(x))*sig*U*V*Z; L=Y*Co(y)*(A**2*V**2+U**2*Z**2)+X*Co(x)*(A**2*U**2+V**2*Z**2)
rep("A5 two A-gaps identity",trig0(R-L-A*(Z**2*Co(a)*S(x-y)**2+Y*Co(y)*V*(U*Z-A*V)+X*Co(x)*U*(V*Z-A*U)),[x,y,a]))
rep("A6 U sig=ZX+AY",trig0(U*sig-Z*X-A*Y,[x,y,a]))
rep("A7 VX-UY=A sin(x-y)",trig0(V*X-U*Y-A*S(x-y),[x,y,a]))
rep("A8 U sin(y-x)-AY=-X sin(a+x-y)",trig0(U*S(y-x)-A*Y+X*S(a+x-y),[x,y,a]))
# ---------- B. numeric
def area(iv):  # iv: list of (l,r) normal-angle intervals (mod 2pi) with density 1; closed body; area by quadrature-free vertices+caps
    iv=sorted((l%(2*np.pi),r-l) for l,r in iv if r-l>1e-15); P=[np.zeros(2)]; A_=0
    for l,w in iv:
        c=2*np.sin(w/2); m=l+w/2; P.append(P[-1]+c*np.array([-np.sin(m),np.cos(m)])); A_+=(w-np.sin(w))/2
    err=np.linalg.norm(P[-1]); P=np.array(P)
    return A_+.5*np.sum(P[:-1,0]*P[1:,1]-P[1:,0]*P[:-1,1]),err
from scipy.optimize import brentq,linprog
star=lambda b: b-np.sin(b)*np.sqrt(1-np.sin(b)**2/4)
def three(b):
    q=np.arcsin(np.sin(b)/2); return [(-q,q),(np.pi-b,np.pi-q),(np.pi+q,np.pi+b)]
rep("B1 three-arc area",all(abs(area(three(b))[0]-star(b))<1e-12 and area(three(b))[1]<1e-12 for b in np.linspace(.05,1.57,40)))
bad=0;n=0
while n<3000:                                    # opposite-window configuration of Section 7
    z=rng.uniform(.1,1.55); e=rng.uniform(.01,z); g=rng.uniform(-1,1)*(z-e)
    u=lambda q:np.array([np.cos(q),np.sin(q)])
    VV=np.sin(z)*u(0)+np.sin(e)*u(g); nv=np.linalg.norm(VV)
    if nv>=2: continue
    mid=np.arctan2(VV[1],VV[0]); h=np.arcsin(nv/2); s1,s2=mid-h,mid+h
    if not(-z<s1<g-e and g+e<s2<z): continue
    n+=1; b=z-e
    ar,err=area([(-z,s1),(s1+np.pi,g-e+np.pi),(g+e+np.pi,s2+np.pi),(s2,z)])
    f=b-np.sin(e)*np.cos(e)+np.sin(e)*np.cos(z)*np.cos(g)-(np.sin(z)**2-np.sin(e)**2)*np.sqrt(1/nv**2-.25)
    if err>1e-9 or abs(ar-f)>1e-9 or f<=star(b): bad+=1
rep("B2 opposite-window closure, area formula, > minimum (3000 samples)",bad==0)
bad=0
for _ in range(3000):                            # lens lemma of Section 6
    b=rng.uniform(.05,1.55); C=np.cos(b); a0=np.arcsin(np.sin(b)/2); a2=rng.uniform(0,a0)
    d=np.arccos(np.sqrt((1+2*C*np.cos(a2)+C*C))/2); m=np.arctan2(np.sin(a2),np.cos(a2)+C)
    pt=lambda q:np.array([np.sin(q),np.cos(q)-C]); P1,P2,P3=pt(m+d),pt(a2),pt(m-d)
    cr=abs(P1[0]*P3[1]-P1[1]*P3[0]); 
    if np.linalg.norm(P1+P3-P2)>1e-9 or abs(cr-.5*np.sin(b)**2*np.tan(d))>1e-9 or m+d>b+1e-9: bad+=1
    if b-np.sin(b)*C-cr<star(b)-1e-9: bad+=1
rep("B3 lens lemma",bad==0)
bad=0;n=0
while n<20000:                                   # three pure arcs, Section 8
    xs=rng.dirichlet([1,1,1])*(b:=rng.uniform(.05,1.55)); c=2*np.sin(xs)
    if 2*max(c)>=sum(c): continue
    An=np.array([np.arccos((c[(i+1)%3]**2+c[(i+2)%3]**2-c[i]**2)/(2*c[(i+1)%3]*c[(i+2)%3])) for i in range(3)])
    if np.any(An<b-xs): continue
    n+=1; T=.5*c[0]*c[1]*np.sin(An[2])
    if b-.5*np.sum(np.sin(2*xs))+T<star(b)-1e-12: bad+=1
rep("B4 admissible three-pure-arc bodies are never below the minimum (20000 samples)",bad==0)
m1=m2=-9
for _ in range(100000):                          # Section 5 inequalities
    w=rng.dirichlet([.5]*4)[:3]*np.pi/2; x_,a_,y_=w
    if min(w)<1e-6: continue
    q=[0,2*x_,2*x_+2*a_,2*(x_+a_+y_)]; v=lambda i,j,k:np.sin((q[j]-q[i])/2)*np.sin((q[k]-q[j])/2)*np.sin((q[k]-q[i])/2)
    M=np.array([v(1,2,3),-v(0,2,3),v(0,1,3),-v(0,1,2)]); SS=sum(np.sin(q[j]-q[i])*M[i]*M[j] for i in range(4) for j in range(i+1,4))
    l=np.tan(a_)/(np.tan(a_)+(np.tan(x_)+np.tan(y_))/2)
    m1=max(m1,(l*np.tan(x_)*(M[0]**2+M[1]**2)+l*np.tan(y_)*(M[2]**2+M[3]**2))/-SS)
    T=min(np.tan(x_),np.tan(y_))
    for l in (0,T/(T+np.tan(a_))):
        m2=max(m2,((1-l)*(np.tan(x_)*M[0]**2+np.tan(y_)*M[3]**2)+l*np.tan(a_)*(M[1]**2+M[2]**2))/-SS)
rep("B5 second variations negative: ratios %.6f, %.6f <1"%(m1,m2),m1<1 and m2<1)

def hexbound(tr):                                # Section 3: |K| >= min_p (|D|/2 - p1 x p3) for random K
    N=1440; th=np.arange(N)*2*np.pi/N; r_=np.ones(N)
    for n in range(2,9): r_+=rng.normal()*np.cos(n*th+rng.uniform(0,7))/n
    r_-=r_.min()-.001; f=np.fft.fftfreq(N,1/N); q=np.fft.fft(r_); q[1]=q[-1]=0
    G=np.ones(N); j=np.abs(f)!=1; G[j]=1/(1-f[j]**2); h=np.real(np.fft.ifft(q*G)); hp=np.real(np.fft.ifft(q*G*1j*f))
    P=np.stack([h*np.cos(th)-hp*np.sin(th),h*np.sin(th)+hp*np.cos(th)],1); Dp=P-np.roll(P,-N//2,0)
    hD=h+np.roll(h,-N//2); u=np.stack([np.cos(th),np.sin(th)],1); ar=lambda Q:.5*np.sum(Q[:,0]*np.roll(Q[:,1],-1)-Q[:,1]*np.roll(Q[:,0],-1))
    K_,DD=ar(P),ar(Dp); nor=lambda v:np.max(u@v/hD); mx=0
    for i in range(0,N//2,12):
        lo,hi=i,i+N//2
        while hi-lo>1:
            m=(lo+hi)//2
            if nor(Dp[m%N]-Dp[i])<1: lo=m
            else: hi=m
        q_=Dp[hi%N]; w_=q_-Dp[i]; mx=max(mx,Dp[i][0]*w_[1]-Dp[i][1]*w_[0])
    return K_-(DD/2-mx),K_
res=[hexbound(0) for _ in range(40)]
rep("B6 Section 3 bound on 40 random bodies (relative slack min %.4f)"%min(a_/b_ for a_,b_ in res),min(a_/b_ for a_,b_ in res)>-5e-3)
# ---------- C. heuristic search in the discretised class (area is concave: iterate LPs)
def search(k,exact,N,starts):
    th=(np.arange(N)+.5)*2*np.pi/N; dt=2*np.pi/N; f=np.fft.fftfreq(N,1/N); G=np.zeros(N); ii=np.abs(f)!=1; G[ii]=1/(1-f[ii]**2)
    H=lambda q: np.real(np.fft.ifft(np.fft.fft(q)*G)); per=N//k if exact else N//2
    Ac=np.zeros((per,N)); 
    for i in range(per): Ac[i,i::per]=1
    eq=np.array([np.cos(th),np.sin(th),np.ones(N)]); be=[0,0,2*np.pi/k/dt]; best=9
    for _ in range(starts):
        q=np.convolve(rng.normal(size=N),np.ones(1),'same'); c=H(q)*rng.uniform(1,30)+.02*rng.normal(size=N); last=9
        for it in range(40):
            if exact: R_=linprog(c,A_eq=np.vstack([Ac,eq[:2]]),b_eq=[1]*per+be[:2],bounds=(0,1),method='highs')
            else: R_=linprog(c,A_ub=Ac,b_ub=[1]*per,A_eq=eq,b_eq=be,bounds=(0,1),method='highs')
            q=R_.x; c=H(q); val=.5*np.sum(c*q)*dt
            if val>last-1e-12: break
            last=val
        best=min(best,last)
    return best
if "--search" in sys.argv:
    for k in (4,6,8,10):
        N=k*30
        print("C k=%d  formula %.6f   best relaxed %.6f   best exact class %.6f   (N=%d, discretisation error O(1/N^2..1/N))"%(k,star(np.pi/k),search(k,False,N,60),search(k,True,N,60),N))
print("ALL PASS" if ok else "SOME CHECK FAILED")
