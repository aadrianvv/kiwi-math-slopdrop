"""Referee checks (independent of the author's scripts). Part A exact (sympy); parts B, C floating point (mpmath).
Exact solutions of Lu = Lap u + al grad div u = 0, homogeneous of degree lam, from solid harmonics h_l:
 U1 = grad h_{lam+1},  U2 = x cross grad h_lam (n=3),  U3 = al z grad h_lam - (al+2) h_lam e_z."""
import sympy as sp, mpmath as mp, cmath, math
def partA():
    t,x,s,y=sp.symbols('t x s y',real=True); I=sp.I; k=1-s; l=I*t; lb=-I*t
    X=x+I*y; Xb=x-I*y; V,G,W=sp.symbols('V G W',real=True)   # W=int|c|^2+k int|D|^2, A=1
    E1=sp.expand(W+l*(lb+2)-l*(l+1)*V-l*Xb-k*(lb+2)*X); E2=sp.expand(G-(l+1)*(l+2)-(k*(l-1)-(l+1))*X)
    re=lambda e: sp.expand(e).subs(I,0); im=lambda e: sp.expand((sp.expand(e)-re(e))/I)
    ys=sp.solve(im(E2),y)[0]; Vs=sp.simplify(sp.solve(im(E1),V)[0].subs(y,ys)); Gs=sp.solve(re(E2),G)[0].subs(y,ys)
    Ws=sp.solve(re(E1),W)[0].subs(V,Vs).subs(y,ys)
    Q=(2-s)*(1+s)*x**2-2*(6-s)*x+12; x0=(4*s-2)/s**2
    out=[ys-t*(3-s*x)/(2-s), Vs-(4*s-2-s**2*x)/(2-s), Gs-(2-(2-s)*x+t**2*Vs), Ws-2*k*(x+t*ys),
     (2-s)**2/(1-s)*((x-2)**2+(ys-t)**2-Gs*Vs)-((2-s)*Q+t**2*(3-s*x)*(5*s-1-s*(1+s)*x)),
     Q.subs(x,x0)-4*(2-s)*(1-s)**3/s**4, Q.subs(x,2)+4*(1-s)**2,
     (3-s*x0)-(2-s)/s, (5*s-1-s*(1+s)*x0)-(1-s)*(2-s)/s]
    print("A:",[sp.simplify(e) for e in out])
    X1,X2,X3,a=sp.symbols('x1 x2 x3 a'); v=(X1,X2,X3); h=sp.Function('h')(*v)
    lap=lambda f:sum(sp.diff(f,q,2) for q in v)
    U=[a*X3*sp.diff(h,q) for q in v]; U[2]-=(a+2)*h; dv=sum(sp.diff(U[i],v[i]) for i in range(3))
    # Lu must be a differential consequence of lap h=0
    H=lap(h); c=[a*X3*sp.diff(H,q)+a**2*sp.diff(X3*H,q) for q in v]; c[2]-=(a+2)*H
    print("A: U3 residual mod (Lap h):",[sp.simplify(lap(U[i])+a*sp.diff(dv,v[i])-c[i]) for i in range(3)])
def F(l,m,n,th):   # degree-l solid harmonic on r=1, regular at th=0; returns (f, f')   (azimuthal m only for n=3)
    x=mp.sin(th/2)**2; b=mp.mpf(n-1)/2+m; A,B=-l,l+n-2
    T=mp.tan(th/2)**m; g=mp.hyp2f1(A,B,b,x); dg=A*B/b*mp.hyp2f1(A+1,B+1,b+1,x)*mp.sin(th)/2
    if n==3: return T*g, T*(dg+m*g/mp.sin(th))
    return g,dg
def det3(l,m,k,th):   # n=3, spherical comps (r,theta,phi/i); domain {theta<th}
    al=k-1; f1,d1=F(l+1,m,3,th); f0,d0=F(l,m,3,th); s=mp.sin(th); c=mp.cos(th)
    U1=[(l+1)*f1,d1,m*f1/s]; U2=[0,-m*f0/s,-d0]     # x cross grad (up to factor i in phi comp.)
    U3=[al*c*l*f0-(al+2)*c*f0, al*c*d0+(al+2)*s*f0, al*c*m*f0/s]
    if m==0: return U1[0]*U3[1]-U1[1]*U3[0]
    return mp.det(mp.matrix([U1,U2,U3]))
def wind(fn,pts):
    v=[fn(p) for p in pts]; return sum(mp.arg(v[(i+1)%len(v)]/v[i]) for i in range(len(v)))/(2*mp.pi)
def rect(a,b,T):   # points cluster near the real axis, because b lies close to the degenerate zero lam=0
    q=[mp.sinh(mp.mpf(i)/5)/500 for i in range(1,60)]; q=[t for t in q if t<T]+[mp.mpf(T)]
    side=[-t for t in reversed(q)]+[mp.mpf(0)]+q; bot=[a+(b-a)*mp.mpf(i)/8 for i in range(1,8)]
    return [mp.mpc(b,t) for t in side]+[mp.mpc(x,T) for x in reversed(bot)]+[mp.mpc(a,t) for t in reversed(side)]+[mp.mpc(x,-T) for x in bot]
def partB():
    print("B: n=3. Number of zeros of the determinant in -0.52<=Re lam<=0.0015, |Im lam|<=6, for")
    print("   nu=1.001,1.05,2,20,0.3. For m=0 the point lam=0 is a degenerate zero for every k (both families reduce to e_z; Section 3 excludes a true eigenvalue there): expected 1,0,0.")
    for th in (0.05,0.6,math.pi/2,2.4,math.pi-0.05,math.pi-0.002):
        P=rect(mp.mpf('-0.52'),mp.mpf('0.0015'),6)
        for m in (0,1,2):
            row=[]
            for nu in (1.001,1.05,2,20,0.3):
                k=(2-2*mp.mpf(nu))/(1-2*mp.mpf(nu))
                D=(lambda l:detn(l,3,k-1,th)) if m==0 else (lambda l:det3(l,m,k,th))
                row.append(mp.nstr(wind(D,P),4))
            print("   th=%.3f m=%d "%(th,m),row,flush=True)
def detn(l,n,al,th):
    f1,d1=F(l+1,0,n,th); f0,d0=F(l,0,n,th); s=mp.sin(th);c=mp.cos(th)
    return (l+1)*f1*(al*c*d0+(al+2)*s*f0)-d1*(al*c*l*f0-(al+2)*c*f0)
def partC():
    print("C: outside thin cone of half-angle eps in R^n, axisymmetric; lam/eps^(n-3) versus cap*c_n*[1-(n-3)/(4(nu-1))]")
    for n,nus in ((4,(1.05,1.2,1.25,1.3,2)),(5,(1.2,1.45,1.55,3)),(6,(1.3,1.7,1.8))):
        S=lambda d:2*mp.pi**(mp.mpf(d)/2)/mp.gamma(mp.mpf(d)/2)   # area of unit sphere in R^d
        cc=(n-3)*S(n-1)/((n-2)*S(n))
        for nu in nus:
            al=1/(1-2*mp.mpf(nu)); pred=cc*(1-(n-3)/(4*(mp.mpf(nu)-1))); r=[]
            for e in ('0.02','0.005','0.001'):
                e=mp.mpf(e); q=e**(n-3); g=lambda y: detn(y*q,n,al,mp.pi-e)
                try: r.append(mp.nstr(mp.findroot(g,(pred*0.9-0.003,pred*1.1+0.003),tol=1e-18),6))
                except Exception as ex: r.append('fail')
            print("   n=%d nu=%s pred %s  got"%(n,nu,mp.nstr(pred,6)),r)
if __name__=="__main__":
    mp.mp.dps=30; partA(); partC(); mp.mp.dps=15; partB()
