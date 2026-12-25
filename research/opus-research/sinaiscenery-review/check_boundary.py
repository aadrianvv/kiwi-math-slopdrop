"""Independent floating-point checks (exploration only).
1. psi' = theta - psi - psi^2, tau = log u, psi = d log(g/u)/d tau, theta = q u^2 F, q = 2/sigma^2.
   F=c/(u^2 log u): theta = q c/tau; local exponent d log(phi)/d log(tau) = tau*psi should tend to 2c/sigma^2.
   F=c/u^2: psi -> rho-1 with rho(rho-1) = 2c/sigma^2.
2. Killed lazy walk (steps -1,0,1 w.p. 1/4,1/2,1/4, sigma^2=1/2): exact recursion for f, p(h) ~ f(0)/f(h);
   local exponents of p, against the same predictions with sigma^2=1/2."""
import math
def rk(theta,t0,t1,s0=0.):
    t,s=t0,s0
    while t<t1:
        d=min(0.05*(1+0*t),t1-t); k=lambda t,s:theta(t)-s-s*s
        a=k(t,s);b=k(t+d/2,s+d*a/2);e=k(t+d/2,s+d*b/2);f=k(t+d,s+d*e); s+=d*(a+2*b+2*e+f)/6; t+=d
    return s
for s2 in(.5,1.,3.):
    for m in(.5,1.,2.):
        c=m*s2/4
        print("log-corrected s2=%g c=%g*s2/4: tau*psi ="%(s2,m),[round(T*rk(lambda t:2*c/s2/t,1.,T),5) for T in(1e2,1e3,1e4)],"predicted",2*c/s2," => exponent 4c/s2 =",4*c/s2)
for c in(.05,.5,2.): print("pure c=%g s2=1: psi="%c,round(rk(lambda t:2*c,0.,60.),6),"rho-1=",round((-1+math.sqrt(1+8*c))/2,6))
def lazy(D,X,marks):
    p,q,o,lg=0.,1.,{},0.
    for x in range(X+1):
        if x in marks:o[x]=math.log(q)+lg
        p,q=q,4*q/(1-D(x))-2*q-p
        if q>1e200: p/=1e200;q/=1e200;lg+=200*math.log(10)
    return o
N=[2**k for k in range(8,21,3)]
for c in(.05,.5):
    o=lazy(lambda u:min(.5,c/(u+1)**2),N[-1],N); r=(1+math.sqrt(1+8*c/.5))/2
    print("lazy walk F~%g/u^2: exponents of 1/p"%c,[round((o[b]-o[a])/math.log(b/a),4) for a,b in zip(N,N[1:])],"rho=",round(r,4))
for m in(.5,1.,2.):
    c=m*.5/4; o=lazy(lambda u:min(.5,c/((u+2)**2*math.log(u+2))),N[-1],N)
    print("lazy walk log-corrected c=%g*s2/4: exponent of h^2 p^2 in 1/log h"%m,[round(2*((o[b]-o[a])-math.log(b/a))/math.log(math.log(b+2)/math.log(a+2)),4) for a,b in zip(N,N[1:])],"predicted",m)
