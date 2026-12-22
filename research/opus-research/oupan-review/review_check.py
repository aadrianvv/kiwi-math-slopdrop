# Independent checks for the referee report. Floating point only.
import numpy as np, sys
from scipy.optimize import minimize, linprog
from mpmath import mp, mpf, sin, cos, asin, pi, quad, sqrt
star=lambda b:b-np.sin(b)*np.sqrt(1-np.sin(b)**2/4)
print("== (a),(b) three-arc body: area three ways, k-width")
mp.dps=30
for k in (4,6,8,12):
    b=pi/k; a=asin(sin(b)/2); iv=[(-a,a),(pi-b,pi-a),(pi+a,pi+b)]
    # support function from h(t)=int_{s<t} sin(t-s) rho(s) ds starting at s0=-b... (closed form on arcs)
    s0=-pi/2
    def h(t):
        t=(t-s0)%(2*pi)+s0; v=mpf(0)
        for l,r in iv:
            if t>l: v+=cos(t-min(t,r))-cos(t-l)
        return v
    Ah=sum(quad(h,[l,r]) for l,r in iv)/2
    kw=[sum(h(mpf(t)+2*pi*j/k) for j in range(k)) for t in (0.0123,0.3,0.5,0.7,1.1,2.9,4.4)]
    n=100000; th=np.linspace(0,2*np.pi,n,endpoint=False)
    # polygon with ~1e5 boundary vertices on the arcs
    P=[];p=np.zeros(2)
    for l,r in iv:
        t=np.linspace(float(l),float(r),33334); c=np.stack([np.cos(t),np.sin(t)],1); P.append(p+c-c[0]); p=P[-1][-1]
    P=np.vstack(P); Ap=.5*np.sum(P[:,0]*np.roll(P[:,1],-1)-P[:,1]*np.roll(P[:,0],-1))
    print(f"k={k}: formula {star(np.pi/k):.12f}  1/2 int h rho {float(Ah):.12f}  polygon {Ap:.12f}  closure {np.hypot(*p):.1e}  w_k-1: max {float(max(abs(x-1) for x in kw)):.1e}")
print("== (c) continuous switch-point search in C(l): random label patterns, SLSQP with exact area")
rng=np.random.default_rng(7)
def ev(w,lab):
    # w: n consecutive lengths mod pi (sum pi), lab in {0,1,-1}; returns area, grad, constraints
    c=np.concatenate([[0],np.cumsum(w)]); d=np.stack([np.sin(c[1:])-np.sin(c[:-1]),np.cos(c[:-1])-np.cos(c[1:])],1)
    A=0.
    for s in (1,-1):
        E=d*(lab==s)[:,None]; C=np.cumsum(E,0); A+=.5*np.sum(C[:-1,0]*E[1:,1]-C[:-1,1]*E[1:,0])
    act=lab!=0; A+=.5*np.sum(w[act]-np.sin(w[act]))
    return A,(d*lab[:,None]).sum(0),w[act].sum()
def run(l,n):
    while True:
        lab=rng.integers(-1,2,n)
        if (lab==1).any() and (lab==-1).any() and (lab==0).any(): break
    w0=rng.dirichlet(np.ones(n)*.7)*np.pi
    cons=[{'type':'eq','fun':lambda w:np.array([w.sum()-np.pi,ev(w,lab)[2]-l,*ev(w,lab)[1]])}]
    r=minimize(lambda w:ev(w,lab)[0],w0,method='SLSQP',bounds=[(0,np.pi)]*n,constraints=cons,options=dict(maxiter=300,ftol=1e-14))
    if np.max(np.abs(cons[0]['fun'](r.x)))<1e-9: return r.fun,r.x,lab
    return None
for k in (4,6,8):
    l=2*np.pi/k; res=[]
    for t in range(int(sys.argv[1])):
        o=run(l,int(rng.integers(4,13)))
        if o: res.append(o)
    v=np.array(sorted(r[0] for r in res)); As=star(np.pi/k)
    bst=min(res,key=lambda r:r[0])
    print(f"k={k}: feasible runs {len(v)}, min-A* = {v[0]-As:.2e}; runs within 1e-7 of A*: {np.sum(v<As+1e-7)}; runs ending above A*+1e-6: {np.sum(v>As+1e-6)}, lowest such {v[v>As+1e-6][0] if np.any(v>As+1e-6) else float('nan'):.8f} (A*={As:.8f}); below A*-1e-9: {np.sum(v<As-1e-9)}")
    m=bst[1]>1e-6; print("   best pattern",[(int(a),round(float(b),5)) for a,b in zip(bst[2][m],bst[1][m])],flush=True)
print("== odd k: class 0<=rho<=1, perimeter 2pi/k, and exact constant k-width class; grid LP with exact areas")
def exact_area(q,N):
    dt=2*np.pi/N; th=(np.arange(N)+.5)*dt; ch=2*np.sin(dt/2)*q; e=np.stack([-np.sin(th)*ch,np.cos(th)*ch],1)
    P=np.vstack([[0,0],np.cumsum(e,0)]); return .5*np.sum(P[:-1,0]*P[1:,1]-P[1:,0]*P[:-1,1])+.5*np.sum(q*q)*(dt-np.sin(dt))
def grid(k,N,exact,starts):
    th=(np.arange(N)+.5)*2*np.pi/N; dt=2*np.pi/N; f=np.fft.fftfreq(N,1/N); G=np.zeros(N); j=np.abs(f)!=1; G[j]=1/(1-f[j]**2)
    H=lambda q:np.real(np.fft.ifft(np.fft.fft(q)*G)); per=N//k; C=[np.cos(th),np.sin(th)]
    if exact:
        Ac=np.zeros((per,N)); 
        for i in range(per): Ac[i,i::per]=1
        Aeq=np.vstack([Ac,C]); be=[1]*per+[0,0]
    else: Aeq=np.vstack([C,np.ones(N)]); be=[0,0,per]
    best=9
    for _ in range(starts):
        q=rng.normal(size=N); c=H(q)*rng.uniform(1,30)+.02*rng.normal(size=N); last=9
        for it in range(40):
            R=linprog(c,A_eq=Aeq,b_eq=be,bounds=(0,1),method='highs'); q=R.x; c=H(q); v=.5*np.sum(c*q)*dt
            if v>last-1e-13: break
            last=v; Q=q
        best=min(best,exact_area(Q,N))
    return best
for k,Ns in ((3,(120,240,480)),(5,(120,240,480)),(4,(120,240,480,960)),(6,(120,240,480,960))):
    s=np.pi/k-np.sin(np.pi/k) if k%2 else star(np.pi/k)
    for N in Ns: print(f"k={k} N={N}: exact k-width class best {grid(k,N,True,25):.8f}"+(f", 0<=rho<=1 class best {grid(k,N,False,25):.8f}, lens" if k%2 else ", A*")+f" {s:.8f}",flush=True)
