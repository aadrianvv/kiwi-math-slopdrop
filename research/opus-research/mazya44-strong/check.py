"""Checks for PROOF.md. Part 1 is exact (sympy); part 2 is floating-point illustration only."""
import sympy as sp
# 1a. spherical component equations (R),(T) for u=r^lam(a e_r+v), with v=(p,q) in (e_th,e_ph)
r,th,ph,l,k=sp.symbols('r theta phi lambda k',positive=True); S=sp.sin(th); C=sp.cos(th)
a,p,q=[sp.Function(n)(th,ph) for n in 'apq']
def div(F): return sp.diff(r**2*F[0],r)/r**2+sp.diff(S*F[1],th)/(r*S)+sp.diff(F[2],ph)/(r*S)
def curl(F): return [(sp.diff(S*F[2],th)-sp.diff(F[1],ph))/(r*S),(sp.diff(F[0],ph)/S-sp.diff(r*F[2],r))/r,(sp.diff(r*F[1],r)-sp.diff(F[0],th))/r]
def grad(f): return [sp.diff(f,r),sp.diff(f,th)/r,sp.diff(f,ph)/(r*S)]
u=[r**l*f for f in (a,p,q)]
W=[x-k*y for x,y in zip(curl(curl(u)),grad(div(u)))]
dv=(sp.diff(S*p,th)+sp.diff(q,ph))/S; c=(sp.diff(S*q,th)-sp.diff(p,ph))/S; D=(l+2)*a+dv
lapa=sp.diff(S*sp.diff(a,th),th)/S+sp.diff(a,ph,2)/S**2
R=-lapa-(l+1)*(l+2)*a+((l+1)-k*(l-1))*D
rot=[sp.diff(c,ph)/S,-sp.diff(c,th)]
T=[rot[0]+l*sp.diff(a,th)-l*(l+1)*p-k*sp.diff(D,th), rot[1]+l*sp.diff(a,ph)/S-l*(l+1)*q-k*sp.diff(D,ph)/S]
print('R,T:',[sp.simplify(sp.expand(w*r**(2-l)-e)) for w,e in zip(W,[R]+T)])
# 1b. algebra on lambda=i tau (A=1)
t,s,x,y,V,G=sp.symbols('t s x y V G',real=True); K=1-s
lam=sp.I*t; X=x+sp.I*y; c2,D2=sp.symbols('c2 D2',real=True)
E1=sp.expand(c2+K*D2+lam*(2-lam)-lam*(lam+1)*V-lam*(x-sp.I*y)-K*(2-lam)*X)
E2=sp.expand(G-(lam+1)*(lam+2)-(K*(lam-1)-(lam+1))*X)
im=lambda e: sp.expand(e).coeff(sp.I,1); re=lambda e: sp.expand(e).coeff(sp.I,0)
Y=t*(3-s*x)/(2-s); VV=(4*s-2-s**2*x)/(2-s); GG=2-(2-s)*x+t**2*VV
sub={y:Y,V:VV,G:GG}
print('ImE2,ImE1,ReE2:',[sp.simplify(e.subs(sub)) for e in (im(E2),im(E1),re(E2))])
print('ReE1:',sp.simplify((re(E1)-(c2+K*D2-2*K*(x+t*y))).subs(sub)))
Q=(2-s)*(1+s)*x**2-2*(6-s)*x+12
print('Phi:',sp.simplify(((x-2)**2+(Y-t)**2-GG*VV)*(2-s)**2/(1-s)-(2-s)*Q-t**2*(3-s*x)*(5*s-1-s*(1+s)*x)))
x0=(4*s-2)/s**2
print('Q(x0),Q(2):',sp.factor(Q.subs(x,x0)),sp.factor(Q.subs(x,2)),' 2-x0:',sp.factor(2-x0))
print('T-factors at x0:',sp.factor(3-s*x0),sp.factor(5*s-1-s*(1+s)*x0))
if __name__=='__main__':
    import numpy as np
    from cone_fem import forms
    for nu in (1.001,1.01,1.05,1.2,2,10,0.3):
        for eps in (.05,.5,1.,1.57,2.3):
            A0,A1,A2=forms(3,nu,eps,120); m=len(A0)
            M=np.vstack([-np.linalg.solve(A0,np.hstack([A1,A2])),np.eye(m,2*m)])
            e=np.linalg.eigvals(M); e=1/e[abs(e)>1e-9]; d=e[np.argmin(abs(e.real+.5))]
            print(nu,eps,'eigenvalue closest to Re=-1/2: %.4f%+.4fi'%(d.real,d.imag),'' if abs(d.real+.5)>.5 else 'IN STRIP')
