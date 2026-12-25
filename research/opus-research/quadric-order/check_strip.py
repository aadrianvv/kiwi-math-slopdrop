"""Floating-point illustration (not part of the proof): the contour solution of PROOF.md, section 3, in the simplest
case, the strip |x|<1 in R^2 (p=1, l=1, n=0), where U^lam(x) = cosh(sqrt(lam) x)/cosh(sqrt(lam)).
G(x,t) = (-1)^j (2j)! /(2 pi i) int_Gamma U^lam(x) cos(sqrt(lam) t) E(lam) T_j(lam) lam^(-j-1) dlam,
E = exp((sigma lam)^s), s odd, rays at angle pi - pi/(3s).  Checks: (1) G(1,t)=t^(2j); (2) independence of Lambda;
(3) five-point Laplacian; (4) growth in t at x=0 : the local exponent of log|G - polynomial part| for s=1 and s=3
(predicted upper bounds for the order: 2s/(2s-1) = 2 and 1.2)."""
from mpmath import mp, mpf, mpc, quad, exp, cosh, cos, sqrt, pi, factorial, log, linspace, inf
mp.dps=30
def G(x,t,j,s,sig,Lam):
    th=pi/(3*s)
    def F(l):
        X=(sig*l)**s; T=sum((-X)**i/factorial(i) for i in range(j//s+1)); r=sqrt(l)
        # cosh(r x)/cosh(r), overflow-free, Re r>=0
        U=(exp(r*(x-1))+exp(-r*(x+1)))/(1+exp(-2*r))
        return U*cos(r*t)*exp(X)*T*l**(-j-1)
    e=exp(1j*(pi-th)); top=max(Lam*4,(400+0*t)**(mpf(1)/s)*2/sig, (8*abs(t))**(mpf(2)/(2*s-1))*4/sig)
    pts=[Lam*(top/Lam)**(mpf(k)/14) for k in range(15)]
    up=quad(lambda r:F(r*e)*e,pts); dn=quad(lambda r:F(r*e.conjugate())*e.conjugate(),pts)
    arc=quad(lambda a:F(Lam*exp(1j*a))*1j*Lam*exp(1j*a),linspace(-(pi-th),pi-th,13))
    return (-1)**j*factorial(2*j)*(up-dn+arc)/(2j*pi)
for s,sig in((1,mpf(1)),(3,mpf(1)/4)):
    for j in(0,2,3):
        t=mpf('1.3'); a=G(mpf(1),t,j,s,sig,mpf(5)); b=G(mpf('0.4'),t,j,s,sig,mpf(5)); c=G(mpf('0.4'),t,j,s,sig,mpf(2))
        h=mpf('1e-4'); x=mpf('0.4')
        L=(G(x+h,t,j,s,sig,mpf(2))+G(x-h,t,j,s,sig,mpf(2))+G(x,t+h,j,s,sig,mpf(2))+G(x,t-h,j,s,sig,mpf(2))-4*c)/h**2
        print("s=%d j=%d trace err %s, Lambda err %s, Laplacian %s"%(s,j,mp.nstr(abs(a-t**(2*j)),3),mp.nstr(abs(b-c),3),mp.nstr(abs(L),3)),flush=True)
# growth: j=0, polynomial solution is 1
for s,sig in((1,mpf(1)),(3,mpf(1)/4)):
    v=[]
    for t in(80,640,5120):
        # evaluated by the residue series for G-1:
        # poles lam=-mu, mu=((k+1/2)pi)^2 ; residue of cosh(rx)/cosh r at x=0 is 2 r_k /sinh(r_k), r_k=i(k+1/2)pi
        S=mpf(0)
        for k in range(0,4000):
            q=(k+mpf(1)/2)*pi; S+=2*(-1)**k*q*cosh(q*t)*exp(-(sig*q*q)**s)/(-q*q)
            if k>5 and (sig*q*q)**s>q*t+80: break
        v.append(log(abs(S)))
    print("s=%d log|G(0,t)-1| at t=80,640,5120:"%s,[mp.nstr(z,6) for z in v],"local exponents",[mp.nstr(log(v[i+1]/v[i],8),4) for i in(0,1)])
    t=mpf(3); S=mpf(0)
    for k in range(60):
        q=(k+mpf(1)/2)*pi; S+=2*(-1)**k*q*cosh(q*t)*exp(-(sig*q*q)**s)/(-q*q)
    print("   residue series vs contour at t=3:",mp.nstr(1+S,12),mp.nstr(G(mpf(0),t,0,s,sig,mpf(2)).real,12),flush=True)
