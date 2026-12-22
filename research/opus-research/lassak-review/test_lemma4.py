"""Independent floating-point test of Lemma 4 / Section 5 of ../lassak/PROOF.md (exploration, not proof).
D = intersection of balls B(z_j,r) in S^d with d(z_i,z_j)<=r (so all centres lie in D). Almost every boundary point x then has
S_x = cot r and x's 'foot' z_j in D, so Corollary 3 holds a.e. and Lemma 4 must hold, although D is in general NOT of constant
width. D has vertices with fat normal cones, which is the case where the theorem is new.
 T1: (log h)'' <= 0 on arcs of N_p at vertices p (c=0).   T1c: control, same with centres NOT in D: must be violated.
 T2: inequality (3) with least admissible c = max(0,h(phi+pi)) at random boundary points and random planes.
 T3: spherical Reuleaux tetrahedron: which boundary points have a partner?  Criterion: n in N_p, p+h(n)n in D.
Run: nice python test_lemma4.py"""
import numpy as np, itertools
rng=np.random.default_rng(5)
nrm=lambda v:v/np.linalg.norm(v)
def H(p,n,Z,cr):
    """h = max n.x/(p.x) over D, exactly: the maximiser is a stationary point on some sphere {z_j.x=cr, j in J}, |J|<=d"""
    best=(-np.inf,p); k,D=Z.shape
    for m in range(1,D):
        for J in itertools.combinations(range(k),m):
            A=Z[list(J)]; x0=np.linalg.lstsq(A,cr*np.ones(m),rcond=None)[0]; t2=1-x0@x0
            if t2<=1e-12: continue
            rho=np.sqrt(t2); E=np.linalg.svd(A)[2][m:]; a,b=E@n,E@p
            # rho|a-h b| = h p.x0 - n.x0
            P,N=p@x0,n@x0
            for h in np.roots([t2*(b@b)-P*P, -2*t2*(a@b)+2*P*N, t2*(a@a)-N*N]):
                if abs(h.imag)>1e-9: continue
                w=a-h.real*b; lw=np.linalg.norm(w)
                if lw<1e-11: continue
                for x in (x0+rho*E.T@w/lw,x0-rho*E.T@w/lw):
                    if (Z@x).min()>=cr-1e-9 and p@x>1e-9 and n@x/(p@x)>best[0]: best=(n@x/(p@x),x)
    return best
def far(p,Z,cr):
    """smallest p.x over D (samples); used to select F(p)<pi/2"""
    X=rng.normal(size=(4000,len(p)))*.8+nrm(Z.sum(0)); X/=np.linalg.norm(X,axis=1)[:,None]
    V=[v for J in itertools.combinations(range(len(Z)),Z.shape[1]-1) for v in vertex(Z,np.arccos(cr),J)]
    X=X[(X@Z.T).min(1)>=cr]; return min([ (X@p).min() if len(X) else 1]+[v@p for v in V])
def centres(d,k,r,ok=True):
    while True:
        a=nrm(rng.normal(size=d+1)); Z=[]
        for _ in range(4000):
            z=nrm(a+rng.normal(size=d+1)*np.tan(r)*0.6)
            if all((np.arccos(np.clip(z@w,-1,1))<=r) for w in Z): Z.append(z)
            if len(Z)==k: break
        if len(Z)==k: return np.array(Z)
def vertex(Z,r,J):
    """point p with p.z_j=cos r, j in J (|J|=d), in D"""
    A=Z[list(J)]; x0=np.linalg.lstsq(A,np.cos(r)*np.ones(len(J)),rcond=None)[0]; t2=1-x0@x0
    if t2<=1e-6: return []
    u=np.linalg.svd(A)[2][-1]
    return [p for p in (x0+np.sqrt(t2)*u,x0-np.sqrt(t2)*u) if (Z@p).min()>=np.cos(r)-1e-9]
def d2(f,t,k): 
    v=[f(t-k),f(t),f(t+k)]; return v[1],(v[2]-v[0])/(2*k),(v[2]-2*v[1]+v[0])/k**2
def T1(d,k,r,trials,Zgen):
    worst=-9; cnt=0
    for _ in range(trials):
        Z=Zgen(d,k,r); J=[(j,p) for j in itertools.combinations(range(k),d) for p in vertex(Z,r,j)]
        for j,p in J[:4]:
            N=(Z[list(j)]-np.cos(r)*p)/np.sin(r)
            a=nrm(rng.dirichlet(np.ones(d))@N); b=nrm(rng.dirichlet(np.ones(d))@N)
            if d==2: a,b=N
            L=np.arccos(np.clip(a@b,-1,1)); g=(b-np.cos(L)*a)/np.sin(L)
            if L<.1 or far(p,Z,np.cos(r))<.03: continue
            f=lambda t:np.log(H(p,np.cos(t)*a+np.sin(t)*g,Z,np.cos(r))[0])
            for t in rng.uniform(.03,L-.03,3):
                w=d2(f,t,.02)[2]
                if np.isfinite(w): worst=max(worst,w); cnt+=1
    return cnt,worst
def bad(d,k,r):   # centres too far apart
    a=nrm(rng.normal(size=d+1)); return np.array([nrm(a+rng.normal(size=d+1)*np.tan(r)*.6) for _ in range(k)])
if __name__=="__main__":
    for d,k in ((2,4),(3,5)):
        for r in (.5,1.,1.2,1.4):
            print("T1  d=%d r=%.2f  samples %d  max (log h)'' = %.2e"%((d,r)+T1(d,k,r,60,centres)),flush=True)
        print("T1c d=%d control    samples %d  max (log h)'' = %.2e"%((d,)+T1(d,k,1.,30,bad)),flush=True)
    for d,k in ((2,4),(3,5)):
        worst=-9;cnt=0
        for _ in range(60):
            r=rng.uniform(.4,1.5); Z=centres(d,k,r); q=rng.normal(size=d+1); c=nrm(Z.sum(0))
            # boundary point on a random ray from the centre
            u=nrm(q-(q@c)*c); T=np.linspace(0,np.pi/2,20001); X=np.outer(np.cos(T),c)+np.outer(np.sin(T),u)
            p=X[np.argmax((X@Z.T).min(1)<np.cos(r))-1]
            B=np.linalg.qr(np.column_stack([p,rng.normal(size=(d+1,2))]))[0]; nn=lambda t:np.cos(t)*B[:,1]+np.sin(t)*B[:,2]
            if far(p,Z,np.cos(r))<.03: continue
            f=lambda t:H(p,nn(t),Z,np.cos(r))
            for t in rng.uniform(0,2*np.pi,3):
                try: h,h1,h2=d2(lambda s:f(s)[0],t,.01)
                except Exception: continue
                c0=max(0,f(t+np.pi)[0])
                if not np.isfinite(h) or h<.02 or c0*h>.9 or f(t)[1]@p<1e-2: continue
                R=(1+h1**2/h**2)*(h+c0)/(1-c0*h); worst=max(worst,(h2+h-R)/R); cnt+=1
        print("T2  d=%d samples %d  max relative (lhs-rhs) = %.2e"%(d,cnt,worst),flush=True)
    # T3 Reuleaux tetrahedron
    for r in (.6,1.2):
        V=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1.]])/np.sqrt(3)
        x=np.arcsin(np.sqrt((1-np.cos(r))/(1+1/3))); Z=np.column_stack([np.sin(x)*V,np.cos(x)*np.ones(4)])
        print("T3  r=%.1f centre distances"%r,np.round(np.arccos(np.clip(Z@Z.T,-1,1))[0,1:],6))
        # edge between vertices 2,3 = points at distance r from z_0,z_1
        A=Z[:2]; x0=np.linalg.lstsq(A,np.cos(r)*np.ones(2),rcond=None)[0]; e1=nrm(Z[2]-x0); e2=nrm((Z[3]-x0)-((Z[3]-x0)@e1)*e1)
        R=np.sqrt(1-x0@x0); al=np.arccos(nrm(Z[3]-x0)@e1)
        for w in (0,.1,.25,.5):
            p=x0+R*(np.cos(w*al)*e1+np.sin(w*al)*e2)
            n0,n1=(Z[:2]-np.cos(r)*p)/np.sin(r); L=np.arccos(n0@n1); g=(n1-np.cos(L)*n0)/np.sin(L); out=[]
            for t in np.linspace(0,L,41):
                n=np.cos(t)*n0+np.sin(t)*g; h=H(p,n,Z,np.cos(r))[0]; q=nrm(p+h*n); out.append(((Z@q).min()-np.cos(r),t/L,np.arctan(h)))
            best=max(out,key=lambda o:o[0]); F=max(o[2] for o in out)
            print("   edge parameter %.2f: smallest violation over N_p %.2e at t/L=%.2f, length %.4f; max extent on arc %.4f; lengths at arc ends %.4f %.4f"%(w,max(0,-best[0]),best[1],best[2],F,out[0][2],out[-1][2]))
