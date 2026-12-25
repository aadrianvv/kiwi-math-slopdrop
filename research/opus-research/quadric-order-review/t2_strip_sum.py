"""Strip |x|<1 in R^2, own code.  Even data f=sum b_kap t^kap, b_kap=(kap!)^(-1/rho) (order rho), summed with the
contour solutions G_kap (one factor exp((sigma lam)^s), sigma=K^-a).  mpmath quadrature on the contour; prints the
trace error at x=1 and log|h(0,t)| against log f(t)."""
from mpmath import mp,mpf,exp,cos,sqrt,pi,factorial,log,nstr,mpc
import mpmath as m, sys
mp.dps=60
rho=mpf('1.5'); KM=int(sys.argv[1]) if len(sys.argv)>1 else 60
import numpy as np
def gl(n):
    x,w=np.polynomial.legendre.leggauss(n); X=[];W=[]
    for a in x:
        a=mpf(float(a))
        for _ in range(4):
            p0,p1=mpf(1),a
            for k in range(2,n+1): p0,p1=p1,((2*k-1)*a*p1-(k-1)*p0)/k
            dp=n*(a*p1-p0)/(a*a-1); a-=p1/dp
        X.append(a);W.append(2/((1-a*a)*dp*dp))
    return list(zip(X,W))
GL=gl(60)
def seg(f,a,b):
    h=(b-a)/2;c=(a+b)/2
    return h*sum(w*f(c+h*x) for x,w in GL)
def Gs(pts,j,s,sig,Lam):
    th=pi/(3*s); top=(2*mpf(160))**(mpf(1)/s)/sig*mpf('1.3'); top=max(top,2*Lam)
    C=[(-1)**i*sig**(s*i)/factorial(i) for i in range(j//s+1)]
    def base(l):
        X=(sig*l)**s; return exp(X)*sum(c*l**(s*i) for i,c in enumerate(C))*l**(-j-1)
    N=[]
    e=exp(1j*(pi-th)); q=(top/Lam)**(mpf(1)/8)
    for i in range(8):
        a=Lam*q**i;b=a*q;h=(b-a)/2
        for x,w in GL: N.append(((a+b)/2+h*x,h*w,0))
    A=[]
    for i in range(2):
        a=(pi-th)*i/2;b=(pi-th)*(i+1)/2;h=(b-a)/2
        for x,w in GL: A.append(((a+b)/2+h*x,h*w))
    res=[mpf(0)]*len(pts)
    def add(l,wt):
        r=sqrt(l); B=base(l)*wt
        for q_,(x,t) in enumerate(pts):
            U=(exp(r*(x-1))+exp(-r*(x+1)))/(1+exp(-2*r)); res[q_]+=(U*cos(r*t)*B).imag   # conj symmetric contour
    for r,w,_ in N: add(r*e,w*e)
    for a,w in A: add(Lam*exp(1j*a),w*1j*Lam*exp(1j*a))
    return [(-1)**j*factorial(2*j)*v/pi for v in res]
ts=[4,8,16,24]
pts=[(mpf(1),mpf(3))]+[(mpf(0),mpf(t)) for t in ts]
for s,a in((5,mpf("0.7")),(9,mpf("0.7"))):
    tot=[mpf(0)]*len(pts); f=[mpf(0)]*len(pts)
    for ka in range(0,KM+1,2):
        K=2*ka+2; sig=mpf(K)**(-a); Lam=mpf(K)**a*mpf('0.5') if s>1 else mpf(K)/2
        g=Gs(pts,ka//2,s,sig,Lam); b=factorial(ka)**(-1/rho)
        tot=[u+b*v for u,v in zip(tot,g)]; f=[u+b*p[1]**ka for u,p in zip(f,pts)]
        last=[abs(b*v) for v in g]
    print("s=%d a=%s: trace err %s;"%(s,nstr(a,3),nstr(abs(tot[0]-f[0]),3)),
          " ".join("t=%d: log f %s log|h| %s (last term %s)"%(t,nstr(log(f[i+1]),5),nstr(log(abs(tot[i+1])),5),nstr(last[i+1],2)) for i,t in enumerate(ts)),flush=True)
