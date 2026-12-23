"""Checks for PROOF.md (Klee K13). Exact part: sympy polynomial identities. Numerical part: random tests (not part of the proof).
Run: python verify.py    Needs numpy, scipy, sympy."""
import numpy as np, sympy as sp
from fractions import Fraction as Fr
# ---------- exact identities ----------
e,p,q1,q2,co,si,s2=sp.symbols('e p q1 q2 co si s2')
# frame: u'=(1,0,0), e=(0,1,0), s=(p,q1,q2), u=(co,si,0)
s=sp.Matrix([p,q1,q2]); up=sp.Matrix([1,0,0]); u=sp.Matrix([co,si,0])
def w(u,s): return (1-e*s.dot(s)-e*s.dot(u)**2)*u+2*e*s.dot(u)*s
rho=1-e*(s.dot(s)-s.dot(u)**2)
mu=1-e*s.dot(s)+e*(-p**2*co+q1**2*(1+co)-2*p*q1*si)
red=lambda f: sp.rem(sp.expand(f),si**2+co**2-1,si)
assert red(rho-w(up,s).dot(u)-(1-co)*mu)==0
print("identity (1): rho_u - w_{u'}.u = (1-cos)mu   exact OK")
# affine in p along chords: s = P u + Q, Q.u=0, |u|=1  (take u=e-frame general by coefficients)
P=sp.symbols('P'); U=sp.symbols('U1:4'); Qv=sp.symbols('Q1:4')
U=sp.Matrix(U);Qv=sp.Matrix(Qv);G=sp.diag(1,-1,0); S=P*U+Qv
kap=(S.T*G*S)[0]+(U.T*G*U)[0]*(1-P**2-Qv.dot(Qv))   # |s|^2=P^2+|Q|^2
assert sp.Poly(sp.expand(kap),P).degree()<=1
print("kappa affine along chords  exact OK")
c,eta,ep=Fr(4,5),Fr(1,10),Fr(1,100)
assert c*c+eta*eta < (1-3*ep)**2                       # ||K||<1-3 eps
assert Fr(1,4)/c - c + eta/2 + 4*ep < 0                # trace sign
print("constants OK; trace bound", Fr(1,4)/c - c + eta/2 + 4*ep)
# ---------- numerical tests ----------
c,eta,ep=.8,.1,.01
rng=np.random.default_rng(0)
unit=lambda k:(lambda x:x/np.linalg.norm(x))(rng.normal(size=k))
def ball():
    x=unit(3); return x if rng.random()<.3 else x*rng.random()**(1/3)
def K(u,s):
    k=c*(s[0]**2-s[1]**2+(u[0]**2-u[1]**2)*(1-s@s)); return np.vstack([-k*np.eye(3),eta*np.eye(3)])
def wn(u,s): return (1-ep*s@s-ep*(s@u)**2)*u+2*ep*(s@u)*s
def y(u,z,s): return np.outer(z,wn(u,s))+(np.eye(6)-np.outer(z,z))@K(u,s)@(np.eye(3)-np.outer(u,u))
def r(u,s): return 1-ep*(s@s-(s@u)**2)
worst=9
for _ in range(100000):
    s=ball();u1,z1=unit(3),unit(6)
    t=10**rng.uniform(-3,.5); u2=u1+t*rng.normal(size=3);u2/=np.linalg.norm(u2);z2=z1+t*rng.normal(size=6);z2/=np.linalg.norm(z2)
    d=r(u2,s)-z2@y(u1,z1,s)@u2
    dist=min(np.sum((u1-u2)**2)+np.sum((z1-z2)**2),np.sum((u1+u2)**2)+np.sum((z1+z2)**2))
    worst=min(worst,d/dist)
print("Lemma 1: min deficit/dist^2 =",worst); assert worst>0
m=-9;M=9
for _ in range(100000):
    u1,z1=unit(3),unit(6)
    if rng.random()<.5: z1[3:]*=.01; z1/=np.linalg.norm(z1)
    sg=rng.choice([-1,1])
    m=max(m,np.trace(y(u1,z1,sg*np.eye(3)[0])[:3])); M=min(M,np.trace(y(u1,z1,sg*np.eye(3)[1])[:3]))
print("trace: max over +-e1 =",m," min over +-e2 =",M); assert m<0<M
for _ in range(20000):   # affinity of y along chords, evenness, visibility of V_s from D
    a,b=ball(),ball();u1=(b-a)/np.linalg.norm(b-a);z1=unit(6);l=rng.random()
    assert np.allclose(y(u1,z1,(1-l)*a+l*b),(1-l)*y(u1,z1,a)+l*y(u1,z1,b)); assert np.allclose(y(-u1,-z1,a),y(u1,z1,a))
    lam=rng.dirichlet(np.ones(4)); pts=[(ball(),unit(3),unit(6)) for _ in lam]
    s=sum(l_*q[0] for l_,q in zip(lam,pts)); be=sum(l_*y(q[1],q[2],q[0]) for l_,q in zip(lam,pts))
    v=unit(3); assert np.linalg.norm(be@v)<=r(v,s)+1e-12
print("affinity, evenness, |beta v|<=rho_v on D  OK")
# rank-one step: a1-component of Pi_u(a1+alpha a0) is cos^2(phi)
for _ in range(2000):
    Q,_=np.linalg.qr(rng.normal(size=(3,3)));a0,a1,nu=Q.T;f=rng.uniform(-1,1);al=rng.normal();u1=np.cos(f)*nu+np.sin(f)*a1
    x=a1+al*a0; assert abs((x-(x@u1)*u1)@a1-np.cos(f)**2)<1e-12
print("ALL CHECKS PASSED")
