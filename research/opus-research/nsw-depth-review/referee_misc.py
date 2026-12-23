"""Referee: (A) elementary inequalities; (B) comparison lemma E h(S)<=Gamma(a)a^-a on random log-concave S; (C) d=1; (D) d=3 by Monte Carlo;
(E) d=1 sharpness of ((d+1)/(d+2))^(d+1) at x0; (F) constants c_s versus 1/e."""
import numpy as np, math
from scipy.special import gamma
rng=np.random.default_rng(3); kap=lambda a:(a/math.e)**a/gamma(a)
a=np.linspace(1e-4,1,20001); print("A: max kappa on (0,1] %.5f (<=1/2), min kappa-a/e %.1e, kappa increasing %s"%(kap(a).max(),(kap(a)-a/math.e).min(),(np.diff(kap(a))>0).all()))
s=np.r_[np.linspace(-.999,-1e-3,2000)]; print("F: max over -1<s<0 of (1+s)^(-1/s) = %.6f < 1/e = %.6f"%(((1+s)**(-1/s)).max(),1/math.e))
# B
t=np.linspace(0,1,40001)[1:]; worst=0
for _ in range(3000):
    al=rng.uniform(.05,.999); T=rng.choice([1,5,60]); x=t*T-T/80002; m=rng.integers(1,5)
    f=np.exp(-np.max([rng.normal()*4*x/rng.choice([1,.1])+rng.normal()*3 for _ in range(m)]+[0*x],0)); f*= (x>rng.choice([0,0,.3*T]))
    f/=f.sum(); S=x/(f@x); worst=max(worst,(f@(S**(al-1)*np.exp((1-al)*S)))/(gamma(al)*al**-al))
print("B: max of E h(S)/(Gamma(a) a^-a) over 3000 random log-concave S: %.5f (claim <=1)"%worst)
# C/E d=1: density ~ g^-(1+al), g = max of affine pieces on an interval (maybe unbounded), integrals piece by piece (Gauss in r or log g)
gx,gw=np.polynomial.legendre.leggauss(24); gx=(gx+1)/2; gw=gw/2
def integ(P,p,k,lam,upto=np.inf):
    tot=0.
    for x0,x1,al,be in P:                                   # g = al+be*x on [x0,x1]
        x1=min(x1,upto)
        if x1<=x0: continue
        if not np.isfinite(x0): return integ([(-x1,np.inf,al,-be)],p,k,lam)*(-1)**k+integ([q for q in P if q[0]>x0],p,k,lam,upto)
        u0=al+be*x0+lam
        if np.isfinite(x1):
            u1=al+be*x1+lam
            if abs(u1-u0)<.1*min(u0,u1): x=x0+(x1-x0)*gx; tot+=(gw*(x1-x0)*x**k*(al+be*x+lam)**-p).sum(); continue
            if max(u1/u0,u0/u1)<1e6: v=u0*(u1/u0)**gx; tot+=(gw*abs(np.log(u1/u0))*v/abs(be)*((v-al-lam)/be)**k*v**-p).sum(); continue
            z=np.array([u0,u1])
        else: z=np.array([u0,np.inf])
        A=al+lam; F=0
        for l in range(k+1): F=F+math.comb(k,l)*(-A)**(k-l)*(z[0]**(l+1-p)-z[1]**(l+1-p))/(p-l-1)
        tot+=F/be**(k+1)
    return tot
def pieces(a,b,lo,hi):
    bp=sorted({lo,hi}|{(a[j]-a[i])/(b[i]-b[j]) for i in range(len(a)) for j in range(i) if lo<(a[j]-a[i])/(b[i]-b[j])<hi}); P=[]
    for x,y in zip(bp,bp[1:]):
        m=(x+y)/2 if np.isfinite(x+y) else (y-1 if np.isfinite(y) else (x+1 if np.isfinite(x) else 0.)); i=(a+b*m).argmax(); P.append((x,y,a[i],b[i]))
    return P
def d1(al,P):
    lam=0.
    if al<1:
        lo,hi=-14,14
        for _ in range(60):
            m=(lo+hi)/2; l=10**m; lo,hi=(m,hi) if l*2*integ(P,3,0,l)/integ(P,2,0,l)<1-al else (lo,m)
        lam=10**lo
    x0=integ(P,3,1,lam)/integ(P,3,0,lam); p=integ(P,1+al,0,0.,x0)/integ(P,1+al,0,0.); return min(p,1-p)
for al in (1.,.8,.5,.2):
    b=9
    for _ in range(4000):
        m=rng.integers(1,5); A=rng.normal(size=m); B=rng.normal(size=m)*10**rng.uniform(-1.5,1.5,m); c=rng.integers(0,3)
        lo=-np.inf if c==0 else -10**rng.uniform(-1.5,1.5); hi=np.inf if c<2 else 10**rng.uniform(-1.5,1.5)
        if (hi==np.inf and B.max()<=.01) or (lo==-np.inf and B.min()>=-.01): continue
        P=pieces(A,B,lo,hi); mn=min(q[2]+q[3]*x for q in P for x in q[:2] if np.isfinite(x)); A=A-mn+10**rng.uniform(-3,0); P=pieces(A,B,lo,hi)
        with np.errstate(all='ignore'): v=d1(al,P)
        if np.isfinite(v): b=min(b,v)
    print(f"C: d=1 a={al}: min depth at x0 {b:.4f} >= kappa {kap(al):.4f}"+("  and ((d+1)/(d+2))^(d+1)=%.4f"%(4/9) if al==1 else ""),flush=True)
# D d=3 weighted Monte Carlo
n=150000; k=1000; i=np.arange(k)+.5; ph=np.arccos(1-2*i/k); th=math.pi*(1+5**.5)*i; E=np.c_[np.cos(th)*np.sin(ph),np.sin(th)*np.sin(ph),np.cos(ph)]
def depth(X,w,c):
    r=9
    for q in range(0,k,100): r=min(r,(((X-c)@E[q:q+100].T>=0)*w[:,None]).sum(0).min()/w.sum())
    return r
for al in (1.,.5,.2):
    b=9
    cnt=0
    while cnt<20:
        Z=rng.exponential(size=(n,3))/rng.gamma(al,size=(n,1))           # orthant, density ~ (1+sum x)^-(3+al)
        m=rng.integers(1,5); B=np.abs(rng.normal(size=(m,3)))*10**rng.uniform(-.5,.5,(m,3)); A=rng.random(m)
        cut=rng.random()<.5; H=rng.random(3)                                  # sometimes truncate to a simplex {<H,x> <= 2}
        g=np.maximum(1,(A+Z@B.T).max(1)); g0=1+Z.sum(1); w=(g/g0)**-(3+al)*((Z@H<=2) if cut else 1.)
        if w.sum()**2/(w@w)<15000: continue              # effective sample size
        cnt+=1
        lam=0.
        if al<1:
            lo,hi=-10,10
            for _ in range(60):
                mm=(lo+hi)/2; l=10**mm; den=g0**(3+al)*(w>0); v=l*4*(den*(g+l)**-5).sum()/(den*(g+l)**-4).sum(); lo,hi=(mm,hi) if v<1-al else (lo,mm)
            lam=10**lo
        q=g0**(3+al)*(w>0)*(g+lam)**-5; x0=(q[:,None]*Z).sum(0)/q.sum()
        L=np.linalg.cholesky(np.cov(Z.T,aweights=w*g**-3.)); Y=np.linalg.solve(L,(Z-x0).T).T
        b=min(b,depth(Y,w,np.zeros(3)))
    print(f"D (Monte Carlo, ESS>=15000, error ~.01): d=3 a={al}: min depth at x0 over 20 random measures {b:.4f} >= kappa {kap(al):.4f}"+("; ((d+1)/(d+2))^(d+1)=%.4f"%(.8**4) if al==1 else "; 1/(d+1)=.25"),flush=True)
