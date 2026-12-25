# named competitors at D=1
import numpy as np
from opt import U,S
from scipy.optimize import minimize_scalar
print("off-centre strip, best shift; circular sector 2+2asin(r/(1-r)); Reuleaux n-gon cut by best triangle(rot/shift)")
def poly_const(n,m=2400):  # support fn of Reuleaux n-gon width 1 by boundary points
    R=1/(2*np.cos(np.pi/(2*n))); P=R*np.exp(2j*np.pi*np.arange(n)/n); out=[]
    for k in range(n):
        c=P[k]; a=P[(k+n//2)%n]-c; b=P[(k+n//2+1)%n]-c; t=np.linspace(0,1,m//n,endpoint=False); out.append(c+np.exp(1j*(np.angle(a)+t*np.angle(b/a))))
    return np.concatenate(out)
def clip(Z,u,h):
    out=[];d=(Z*np.conj(u)).real-h
    for i in range(len(Z)):
        j=(i+1)%len(Z)
        if d[i]<=0: out.append(Z[i])
        if (d[i]<0)!=(d[j]<0) and d[i]!=d[j]: out.append(Z[i]+(Z[j]-Z[i])*d[i]/(d[i]-d[j]))
    return np.array(out)
per=lambda Z:abs(np.roll(Z,-1)-Z).sum()
rng=np.random.default_rng(1)
for r in (.1,.2,.255,.27,.285,.295,.32,.36,.40,.42):
    g=lambda s:-(sum(np.sqrt(1-4*h*h)for h in (r+s,r-s))+ (np.arcsin(2*(r+s))+np.arcsin(2*(r-s))))
    ss=np.linspace(0,.5-r-1e-9,200); st=max(-g(s) for s in ss); sec=2+2*np.arcsin(min(1,r/(1-r))); best={}
    for n in (3,5,7,9,801):
        Z=poly_const(n) if n<800 else .5*np.exp(2j*np.pi*np.arange(2401)/2401); b=0
        for q in range(150):
            A=np.pi/3+rng.normal()*.15*(q%3>0);B=np.pi/3+rng.normal()*.15*(q%3>0); ro=rng.uniform(0,2*np.pi) if q%2 else np.pi*(q%12)/6
            c=(rng.normal()+1j*rng.normal())*.03*(q%5>1); W=Z-c
            for p in (0,np.pi-A,2*np.pi-A-B): 
                if len(W)>2: W=clip(W,np.exp(1j*(p+ro)),r)
            if len(W)>2: b=max(b,per(W))
        best[n]=round(b-U(r),5)
    print("r=%.3f  strip %+.2e  sector %+.3f  cut Reuleaux/disc %s"%(r,st-U(r),sec-U(r),best),flush=True)
