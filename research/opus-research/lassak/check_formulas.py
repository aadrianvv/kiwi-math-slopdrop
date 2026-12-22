"""Floating-point sanity checks (not part of the proof) for PROOF.md.
(A) Lemma 4 formula  h''+h = |M'-lam M|^2-type expression, for random smooth cones C in R^4.
(B) identity eta.D2f(Y)eta = (|M||X|^-1) S(xi,xi) and |xi| >= |eta_perp|.
(C) inequality of Lemma 2, S >= cot s, on a smooth constant-width example is an equality/inequality.
Run: python check_formulas.py"""
import numpy as np
from scipy.optimize import brentq, minimize
rng=np.random.default_rng(1)
d=3
def setup():
    A=rng.normal(size=(d,d)); A=A@A.T/6+0.15*np.eye(d); c=rng.normal(size=d)*0.1
    f=lambda Y: np.sqrt(Y@A@Y)+c@Y          # support function of an ellipsoid Q
    grad=lambda Y: A@Y/np.sqrt(Y@A@Y)+c
    def hess(Y):
        r=np.sqrt(Y@A@Y); return A/r-np.outer(A@Y,A@Y)/r**3
    return A,c,f,grad,hess
worstA=worstB=0
for _ in range(200):
    A,c,f,grad,hess=setup(); Ai=np.linalg.inv(A)
    # C = cone{(-v,1): v in Q};  M in C iff M_e>0 and (v-c)Ai(v-c)<=1, v=-M_perp/M_e
    G=lambda M: M[-1]**2-(-M[:-1]-c*M[-1])@Ai@(-M[:-1]-c*M[-1])
    p=np.append(-c,1)+0.3*np.append(rng.normal(size=d)*0.05,0); p/=np.linalg.norm(p)
    B=np.linalg.qr(np.column_stack([p,rng.normal(size=(d+1,2))]))[0]; n0,g0=B[:,1],B[:,2]
    n=lambda t: np.cos(t)*n0+np.sin(t)*g0
    def h(t):
        F=lambda x: G(x*p-n(t)); hi=1.
        while F(hi)<=0 or (hi*p-n(t))[-1]<=0: hi*=2
        # largest root of the quadratic F
        a=G(p); b=(F(1)-F(-1))/2; c0=F(0); return (-b+np.sqrt(b*b-4*a*c0))/(2*a)
    t=0.; e=1e-4
    H,Hp,Hpp=h(t),(h(e)-h(-e))/(2*e),(h(e)-2*h(0)+h(-e))/e**2
    M=H*p-n(0); Mp=Hp*p-g0; mu=M[-1]; v=-M[:-1]/mu; lam=Mp[-1]/mu
    Y=Ai@(v-c); Y/=np.linalg.norm(Y); X=np.append(Y,f(Y))
    vp=-(Mp-lam*M)[:-1]/mu
    R=np.linalg.pinv(hess(Y))
    # hess is singular along Y; restrict to Y-perp
    P=np.eye(d)-np.outer(Y,Y); U=np.linalg.svd(P)[0][:,:2]
    R=U@np.linalg.inv(U.T@hess(Y)@U)@U.T
    rhs=mu*vp@R@vp/(X@p)
    worstA=max(worstA,abs(Hpp+H-rhs)/abs(rhs))
    # (B): S from finite differences of the unit normal along the unit-sphere surface
    eta=rng.normal(size=d); k=1e-5
    x=lambda Y:(lambda Z:Z/np.linalg.norm(Z))(np.append(Y,f(Y)))
    m=lambda Y:(lambda Z:Z/np.linalg.norm(Z))(np.append(-grad(Y),1))
    dx=(x(Y+k*eta)-x(Y-k*eta))/(2*k); dm=(m(Y+k*eta)-m(Y-k*eta))/(2*k)
    lhs=eta@hess(Y)@eta; Mh=np.append(-grad(Y),1)
    rhsB=np.linalg.norm(Mh)*np.linalg.norm(X)*(-dm@dx)
    worstB=max(worstB,abs(lhs-rhsB)/abs(lhs))
    assert np.linalg.norm(X)*np.linalg.norm(dx)>=np.linalg.norm(eta-(eta@Y)*Y)-1e-7
print("A: max relative error of h''+h formula  %.2e"%worstA)
print("B: max relative error of curvature identity %.2e"%worstB)

# (D) Inequality (3) of Lemma 4 tested on bodies of constant width on S^2: caps and spherical Reuleaux triangles
#     (D itself), with the least admissible c(phi). Reports the largest value of LHS - RHS (should be <= ~0).
def boundary(kind,par,N=20001):
    if kind=="cap":
        t=np.linspace(0,2*np.pi,N); r=par
        return np.stack([np.sin(r)*np.cos(t),np.sin(r)*np.sin(t),np.cos(r)*np.ones(N)],1)
    r=par; V=[np.array([np.sin(r)*np.cos(a),np.sin(r)*np.sin(a),np.cos(r)]) for a in (0,2*np.pi/3,4*np.pi/3)]
    out=[]
    for i in range(3):
        o,a,b=V[i],V[(i+1)%3],V[(i+2)%3]; s=np.arccos(o@a)
        u=(a-np.cos(s)*o)/np.sin(s); w=(b-np.cos(s)*o)/np.sin(s); al=np.arccos(u@w); w=(w-np.cos(al)*u)/np.sin(al)
        t=np.linspace(0,al,N)[:,None]; out.append(np.cos(s)*o+np.sin(s)*(np.cos(t)*u+np.sin(t)*w))
    return np.concatenate(out)
worstD=-1e9; count=0
for kind,par in [("cap",.2),("cap",.5),("cap",.75),("reu",.3),("reu",.6),("reu",.9)]:
    P=boundary(kind,par)
    for _ in range(60):
        p=P[rng.integers(len(P))]; q=np.cross(p,[0,0,1.]); q/=np.linalg.norm(q); r2=np.cross(p,q)
        if (P@p).min()<1e-3: continue
        nn=lambda t:np.cos(t)*q+np.sin(t)*r2
        H=lambda t:(P@nn(t)/(P@p)).max()
        t=rng.uniform(0,2*np.pi); k=5e-3; h0,hp,hm=H(t),H(t+k),H(t-k)
        c=max(0,(-(P@nn(t))/(P@p)).max())
        if h0<1e-2 or c*h0>=.98: continue
        d1=(hp-hm)/(2*k); d2=(hp-2*h0+hm)/k**2
        rhs=(1+d1**2/h0**2)*(h0+c)/(1-c*h0); worstD=max(worstD,(d2+h0-rhs)/rhs); count+=1
print("D: Lemma 4 inequality, %d samples, max relative (LHS-RHS) %.2e"%(count,worstD))
