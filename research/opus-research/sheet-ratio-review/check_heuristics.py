"""Sanity checks (floating point, not part of any proof). Usage: python check_heuristics.py
(a) one Brownian motion (simple random walk, N steps): Var of (L^x-L^0)/sqrt(4 x L^0).
(b) quadrature of E|S cap S'| for two lines sharing w: is the bound C x R1 log(1/x) of Lemma 4.2 respected?
(c) crude simulation of h(x)/(x log 1/x)^(1/2) against 4 zeta, u in [1,2]."""
import numpy as np, math, time
from scipy.stats import norm
rng=np.random.default_rng(1)
# (a)
N=100_000; R=3000
for k in (10,30):
    z=[]
    for _ in range(R//2):
        s=np.cumsum(2*rng.integers(0,2,N,dtype=np.int8).astype(np.int32)-1)
        a=np.count_nonzero(s==0); b=np.count_nonzero(s==k)
        if a>0: z.append(((b-a)/math.sqrt(N), a/math.sqrt(N)))
    z=np.array(z); x=k/math.sqrt(N)
    for lo in (0,0.3,0.8):
        m=z[:,1]>lo; q=z[m,0]/np.sqrt(4*x*z[m,1])
        print(f"(a) x={x:.3f} L0>{lo}: n={m.sum()} mean={q.mean():+.3f} var={q.var():.3f}",flush=True)
# (b) P(0<w+Z<=x,0<w+Z'<=x), w~N(0,t), Z,Z'~N(0,tau t) indep.
gl,gw=np.polynomial.legendre.leggauss(400)
for eta in (0.1,0.5):
  for x in (1e-2,1e-3,1e-4):
    tau=x**(2-eta); lt=np.linspace(math.log(1e-14),0,1200); tot=[]
    for l in lt:
        t=math.exp(l); sd=math.sqrt(tau*t); H=x+9*sd
        w=(gl*(H+9*sd)+x)/2; ww=gw*(H+9*sd)/2   # [-9sd, x+9sd]
        p=norm.cdf((x-w)/sd)-norm.cdf(-w/sd)
        tot.append(t*np.sum(ww*p*p*np.exp(-w*w/2/t))/math.sqrt(2*math.pi*t))
    I=np.trapezoid(tot,lt); L=math.log(1/x); R1=x/math.sqrt(2*tau)
    print(f"(b) eta={eta} x={x:g}: E|S^S'|={I:.3e} ratio to x*R1*log={I/(x*R1*L):.3f}; E|S^S'|/E|S|={I/(x*math.sqrt(2/math.pi)):.3f}",flush=True)
# (c)
def run(x,n,sub):
    dt=1/n; du=x*x/sub; m=int(1/du); X=np.concatenate([[0],np.cumsum(rng.standard_normal(n,dtype=np.float32)*math.sqrt(dt))]).astype(np.float32)
    best=0; best2=0; z=0; lmin=9
    for j in range(m+1):
        u=1+j*du; d=np.diff(X)
        def L(y):
            return (abs(X[-1]-y)-abs(y)-float(np.sum(np.where(X[:-1]>y,d,-d),dtype=np.float64)))/u
        l0=L(0.0); lx=L(x); lmin=min(lmin,l0)
        if l0>1e-3: best=max(best,abs(lx/l0-1)); z=max(z,(u*l0)**-0.5)
        if l0>=0.3: best2=max(best2,abs(lx-l0)*math.sqrt(u/l0))
        X[1:]+=np.cumsum(rng.standard_normal(n,dtype=np.float32)*np.float32(math.sqrt(du*dt)))
    D=math.sqrt(x*math.log(1/x))
    return best/D,4*z,best2/D,lmin
for x,n,reps in ((0.1,20000,40),(0.05,40000,16),(0.025,80000,6)):
    t0=time.time(); r=np.array([run(x,n,2) for _ in range(reps)])
    b=r[r[:,2]>0,2]; g=r[r[:,3]>0.3]; q=g[:,0]/g[:,1]
    print(f"(c) x={x}: sheets={reps}; sup over lines with l_u>=0.3 of |L^x-l|(u/l)^(1/2)/Delta (limit 4): median {np.median(b):.2f} range {b.min():.2f}-{b.max():.2f}; "
          f"sheets with inf l>0.3: {len(g)}, h/(Delta*4 zeta) (limit 1): {np.round(np.sort(q),2)}  [{time.time()-t0:.0f}s]",flush=True)
