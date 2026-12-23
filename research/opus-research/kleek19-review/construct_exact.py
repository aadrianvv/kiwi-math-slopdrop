"""Independent referee test (exact rational arithmetic) of the construction in kleek19/PROOF.md.
K is given as a finite union of rational polytopes (points, segments, squares, cubes) in E^2 or E^3.
For chosen directions e and deliberately bad starting points q (corners, saddles, accumulation points) the
program runs the proof's dimension-raising argument: start with D={q}; evaluate the first-hit height h exactly
on a grid; if midpoint concavity fails at (w1,w2), sweep D+[a1,a2] in direction e to first contact, which gives
D* of one dimension more; verify EXACTLY that D* is a contact set; repeat.  Then it assembles
C = N ∩ ⋂(S_e+te) and tests membership by exact polytope intersection tests.
Every reported comparison is exact; concavity/convexity is tested only at finitely many rational points."""
import itertools, random, sys, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def mul(c,a): return tuple(c*x for x in a)
def basis(n): return [tuple(F(int(i==j)) for j in range(n)) for i in range(n)]
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def rank(vs):
    M=[list(v) for v in vs]; r=0
    for c in range(len(M[0]) if M else 0):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for i in range(r+1,len(M)):
            f=M[i][c]/M[r][c]; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        r+=1
    return r

class Poly:                      # convex polytope: vertices + edge directions
    def __init__(s,verts,edges): s.v=[tuple(map(F,x)) for x in verts]; s.e=[tuple(map(F,x)) for x in edges]
    def lohi(s):
        a=np.array([[float(c) for c in x] for x in s.v]); return a.min(0),a.max(0)

def normals(P,D,n):              # enough valid normals to cut out P-D exactly, in any dimension of P-D
    E=[]
    for u in P.e+D.e+basis(n):
        if all(rank([u,x])==2 for x in E): E.append(u)
    out=[(-u[1],u[0]) for u in E] if n==2 else [cross(a,b) for a,b in itertools.combinations(E,2)]
    return out+[mul(-1,x) for x in out]

class World:
    def __init__(s,n,pieces):
        s.n=n; s.P=pieces; b=[p.lohi() for p in pieces]
        s.lo=np.array([x[0] for x in b]); s.hi=np.array([x[1] for x in b])
    def near(s,D,r):             # float prefilter with a safety margin
        lo,hi=D.lohi(); m=float(r)+1e-6
        return [s.P[i] for i in np.nonzero(np.all((s.lo<=hi+m)&(s.hi>=lo-m),axis=1))[0]]
    def hrep(s,D,r):             # list over pieces near D of [(nu,H)] describing P-D
        return [[(nu,max(dot(nu,v) for v in P.v)-min(dot(nu,d) for d in D.v)) for nu in normals(P,D,s.n)] for P in s.near(D,r)]
    def free(s,D): return all(any(H<0 for _,H in h) for h in s.hrep(D,0))

def intervals(hr,e,x):           # {s : (D+x+s e) meets K}: closed intervals
    out=[]
    for h in hr:
        lo=hi=None; ok=True
        for nu,H in h:
            a=dot(nu,e); b=H-dot(nu,x)
            if a==0:
                if b<0: ok=False;break
            elif a>0: hi=b/a if hi is None else min(hi,b/a)
            else: lo=b/a if lo is None else max(lo,b/a)
        if ok and lo<=hi: out.append((lo,hi))
    return out
def first(hr,e,x,start,cap):     # first s in [start,cap] at which D+x+se meets K
    c=[max(lo,start) for lo,hi in intervals(hr,e,x) if hi>=start]
    return min(c+[cap])

def eperp(e):
    n=len(e); B=[]
    if n==2: return [(-e[1],e[0])]
    for u in basis(3):
        c=cross(e,u)
        if any(c) and (not B or rank(B+[c])==len(B)+1): B.append(c)
    return B[:2]

def is_contact(W,D,facets,e,tau):
    hr=W.hrep(D,tau*max(abs(c) for c in e)); iv=intervals(hr,e,(F(0),)*W.n)
    return any(lo<=0<=hi for lo,hi in iv) and not any(hi>=-tau and lo<0 for lo,hi in iv) and all(W.free(f) for f in facets)

def build(W,q,e,sigma,m=3,rnd=None):
    """returns (D, k, sigma, gradient functional n_e) with h concave on the grid of step sigma"""
    n=W.n; B=eperp(e)
    if rnd is not None and n==3:            # random rational basis of e-perp, so that the grid is not adapted to K
        c=[F(rnd.randint(-9,9),10) for _ in range(4)]
        if c[0]*c[3]-c[1]*c[2]!=0: B=[add(mul(c[0],B[0]),mul(c[1],B[1])),add(mul(c[2],B[0]),mul(c[3],B[1]))]
    D=Poly([q],[]); facets=[]; hist=[]
    tau=sigma*4
    while not is_contact(W,D,[],e,tau):
        tau/=4; sigma/=4
        if sigma<F(1,10**15): return None
    rng=range(-2*m,2*m+1); pts=list(itertools.product(rng,repeat=n-1))
    tries=0; S=tau; sigma=S/(16*m)
    while True:
        tries+=1
        if tries>60: raise RuntimeError("no convergence")
        cap=S/8; zero=(F(0),)*n
        hr=W.hrep(D,4*S*max(abs(c) for c in e)+4*m*sigma*sum(max(abs(c) for c in b) for b in B))
        w={p:tuple(sum(F(p[j])*sigma/2*B[j][i] for j in range(n-1)) for i in range(n)) for p in pts}
        h={p:first(hr,e,w[p],-S,cap) for p in pts}
        if min(h.values())<-S/8 or h[(0,)*(n-1)]!=0:      # constants (rho) small enough: S (=eta) stays
            sigma/=4; continue
        ev=[p for p in pts if all(c%2==0 for c in p)]; best=None
        for a,b in itertools.combinations(ev,2):
            mid=tuple((x+y)//2 for x,y in zip(a,b)); d=(h[a]+h[b])/2-h[mid]
            if d>0 and (best is None or d>best[0]): best=(d,a,b)
        if best is None: break
        d,a,b=best; k=d/2
        a1=add(w[a],mul(h[a]-k,e)); a2=add(w[b],mul(h[b]-k,e)); I=sub(a2,a1)
        if rank(D.e+[I])!=len(D.e)+1: S/=4; sigma/=4; continue  # Case 1 of Claim A: scale too coarse for relbd D
        N=Poly([add(v,a1) for v in D.v]+[add(v,a2) for v in D.v],D.e+[I])
        lo=first(W.hrep(N,2*S*max(abs(c) for c in e)),e,zero,-S,S)
        if lo<=-S or lo>=S: S/=4; sigma/=4; continue
        sh=lambda P:Poly([add(v,mul(lo,e)) for v in P.v],P.e)
        fac=[sh(Poly([add(v,a1) for v in D.v],D.e)),sh(Poly([add(v,a2) for v in D.v],D.e))]
        fac+=[sh(Poly([add(v,a1) for v in f.v]+[add(v,a2) for v in f.v],f.e+[I])) for f in facets]
        N=sh(N)
        if not is_contact(W,N,fac,e,S+lo): S/=4; sigma/=4; continue
        hist.append((len(N.e),float(d),float(sigma))); D,facets=N,fac; S=min(S/16,(S+lo)/2); sigma=S/(16*m)
    # supergradient of h at 0: gradient at a generic nearby point, checked exactly on the grid
    zero=(F(0),)*n; small=sigma/64
    g0=[F(3,7),F(2,11)][:n-1]; H=lambda c:first(hr,e,tuple(sum(c[j]*small*B[j][i] for j in range(n-1)) for i in range(n)),-S,cap)
    base=H(g0); st=F(1,1000)
    gr=[(H([g0[j]+(st if j==i else 0) for j in range(n-1)])-base)/(st*small) for i in range(n-1)]
    if not all(h[p]<=sum(gr[j]*F(p[j])*sigma/2 for j in range(n-1)) for p in pts): gr=None
    # functional s - p.w as a covector: solve nu.B_j=-gr_j, nu.e=1
    nu=None
    if gr is not None:
        M=[list(b)+[-g] for b,g in zip(B,gr)]+[list(e)+[F(1)]]
        for c in range(n):
            p=next(i for i in range(c,n) if M[i][c]!=0); M[c],M[p]=M[p],M[c]
            M[c]=[x/M[c][c] for x in M[c]]
            for i in range(n):
                if i!=c: M[i]=[x-M[i][c]*y for x,y in zip(M[i],M[c])]
        nu=tuple(M[i][n] for i in range(n))
    return dict(D=D,k=len(D.e),sigma=sigma,m=m,S=S,cap=cap,hr=hr,e=e,nu=nu,hist=hist,hvals=len(set(h.values())))

def inS(c,x):                    # x + T in U, T = D - [0, 2cap] e  (exact)
    return not any(hi>=-2*c['cap'] and lo<=0 for lo,hi in intervals(c['hr'],c['e'],x))

def assemble(W,cs,rnd,name,cand,samples=500):
    n=W.n; A=np.array([[float(c) for c in x['nu']] for x in cs])
    R=0
    for i in range(n):
        for sg in (1,-1):
            c=np.zeros(n); c[i]=-sg; r=linprog(c,A_ub=A,b_ub=np.ones(len(A)),bounds=[(None,None)]*n)
            if r.status!=0: print(f"  [{name}] normals do not positively span; skipped"); return
            R=max(R,-r.fun)
    # radius (sup norm) on which every S_e is described by its grid
    rad=min(min(x['cap'],x['m']*x['sigma'])/(8*n*max(1,max(abs(c) for c in x['e']))**2) for x in cs)
    t=F(int(10**6*0.4/(R+1)),10**6)*rad
    def inC1(x): return all(inS(c,sub(x,mul(t,c['e']))) for c in cs)
    half=F(12,10)*F(int(R*1000)+1,1000)*t
    X=[tuple(F(rnd.randint(-10**6,10**6),10**6)*half for _ in range(n)) for _ in range(samples)]
    M=[inC1(x) for x in X]; mem=[x for x,b in zip(X,M) if b]
    lin=[all(dot(c['nu'],x)<t for c in cs) for x in X]
    viol=sum(b and not l for b,l in zip(M,lin))
    pairs=[(rnd.choice(mem),rnd.choice(mem)) for _ in range(samples)] if mem else []
    badmid=sum(not inC1(mul(F(1,2),add(a,b))) for a,b in pairs)
    # extreme pairs: push members outward to the boundary, then test random convex combinations
    ext=[]
    for _ in range(150):                      # shoot from 0 in random directions, bisect to the boundary of C
        v=tuple(F(rnd.randint(-10**4,10**4),10**4)*half for _ in range(n)); lo,hi=F(0),F(1)
        if inC1(v): lo=F(1)
        else:
            for _ in range(20):
                md=(lo+hi)/2
                if inC1(mul(md,v)): lo=md
                else: hi=md
        ext.append(mul(lo,v))
    badext=0; ne=0
    for _ in range(samples):
        if len(ext)<2: break
        a,b=rnd.sample(ext,2); l=F(rnd.randint(1,99),100); ne+=1
        badext+=not inC1(add(mul(l,a),mul(1-l,b)))
    # erosion part N: every sampled x outside the local box must be killed by some u with u+[-eps,eps]^n free
    eps=half; killed=tot=0
    for j in range(60):
        r=half*F(3,2)*F(4)**(j%12)
        x=tuple(F(rnd.randint(-1000,1000),1000)*r for _ in range(n))
        if max(abs(c) for c in x)<=half: continue
        tot+=1; ok=False
        for k in cand:
            u=sub(k,x)
            if W.free(Poly(list(itertools.product(*[(c-eps,c+eps) for c in u])),basis(n))) and inside(W,u): ok=True;break
        if not ok:                               # large |x|: any deep u in U with u+x outside U is a witness
            lo,hi=W.lo.min(0),W.hi.max(0)
            for _ in range(400):
                u=tuple(F(int(1000*rnd.uniform(a,b)),1000) for a,b in zip(lo,hi))
                if not inside(W,u) or not W.free(Poly(list(itertools.product(*[(c-eps,c+eps) for c in u])),basis(n))): continue
                y=add(u,x)
                if not inside(W,y) or not W.free(Poly([y],[])): ok=True; break
        killed+=ok
    print(f"  [{name}] directions {len(cs)}, dims k of D: {[c['k'] for c in cs]}, t={float(t):.2e}, box half-width={float(half):.2e}")
    print(f"     exact samples {samples}: in C {len(mem)}, members violating x.n_e<t: {viol}; members of polytope not in C {sum(l and not b for b,l in zip(M,lin))}")
    print(f"     midpoint failures {badmid}/{len(pairs)}, failures on boundary-pushed pairs {badext}/{ne}; 0 in C: {inC1((F(0),)*n)}; erosion kills {killed}/{tot} outer points")

def inside(W,u): return W.inside(u)
def cube(c): n=len(c); return Poly(list(itertools.product(*[(x,x+1) for x in c])),basis(n))
def seg(a,b): a=tuple(map(F,a)); b=tuple(map(F,b)); return Poly([a,b],[sub(b,a)])
def pt(a): return Poly([a],[])

def run(W,name,qs,dirs,cand,rnd,sigma,per=3):
    t0=time.time(); cs=[]; hard=0; fail=0; noacc=0; retry=0
    queue=[tuple(map(F,e)) for e in dirs]; added=0
    while True:
        if not queue:                        # greedy form of the compactness step of Section 4: find y with max y.n_e small, use e=y
            A=np.array([[float(z) for z in c['nu']] for c in cs]); A/=np.linalg.norm(A,axis=1)[:,None]; n=W.n
            worst=(9,None)
            for i in range(n):
                for sg in (1,-1):            # y_i=sg, |y_j|<=1, minimise tau >= y.n_e
                    bd=[(-1,1)]*n+[(None,None)]; bd[i]=(sg,sg)
                    r=linprog([0]*n+[1],A_ub=np.hstack([A,-np.ones((len(A),1))]),b_ub=np.zeros(len(A)),bounds=bd)
                    if r.fun<worst[0]: worst=(r.fun,r.x[:n])
            if worst[0]>0.03 or added>=40: break
            added+=1; queue=[tuple(F(round(z*1000),1000) for z in worst[1])]
        e=queue.pop(0); got=[]
        for q in qs:
            if len(got)>=per: break     # per candidates, the least tilted normal is kept
            # want q reached from below through U
            if any(hi>=-sigma and lo<0 for lo,hi in intervals(W.hrep(Poly([q],[]),8*sigma*max(abs(c) for c in e)),e,(F(0),)*W.n)): continue
            if not W.inside(sub(q,mul(sigma/2,e))): continue
            c=None
            for att in range(6):             # grid concavity can miss a thin wedge: then no supergradient fits; use a new grid
                c=build(W,q,e,sigma,rnd=rnd if att else None)
                if c is None or c['nu'] is not None: break
                retry+=1
            if c is None: noacc+=1; continue
            if c['nu'] is None: fail+=1; continue
            if c['k']==0 and c['hvals']<=2 and rnd.random()<.8: continue    # prefer hard contacts
            hard+=c['k']>0; got.append(c)
        if got: cs.append(min(got,key=lambda c:dot(c['nu'],c['nu'])/dot(c['e'],c['e'])))
    print(f"{name}: contact sets built {len(cs)} ({added} from the greedy covering step, final min max y.n_e/|n_e| {worst[0]:.3f}), with dimension raised {hard}, grid retries {retry}, no supergradient after retries {fail}, q not accessible along e {noacc}; steps (dim,violation,scale) e.g. {[c['hist'] for c in cs if c['hist']][:3]}")
    assemble(W,cs,rnd,name,cand); print(f"  time {time.time()-t0:.0f}s",flush=True)

def koch(level):                 # quadratic Koch island, closed polyline with rational vertices
    P=[(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
    for _ in range(level):
        Q=[]
        for a,b in zip(P,P[1:]+P[:1]):
            d=mul(F(1,4),sub(b,a)); r=(-d[1],d[0]); c=a
            for st in (d,r,d,mul(-1,r),mul(-1,r),d,r,d): Q.append(c); c=add(c,st)
        P=Q
    return P
def inpoly(P,u):
    c=False
    for a,b in zip(P,P[1:]+P[:1]):
        if (a[1]>u[1])!=(b[1]>u[1]) and u[0]<a[0]+(u[1]-a[1])*(b[0]-a[0])/(b[1]-a[1]): c=not c
    return c

if __name__=="__main__":
    seed=int(sys.argv[1]) if len(sys.argv)>1 else 1; rnd=random.Random(seed)
    D2=[(1,0),(-1,0),(0,1),(0,-1),(2,1),(-2,-1),(1,-2),(-1,2),(3,-1),(-1,-3)]
    D3=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1),(1,1,1),(1,-2,3)]
    only=sys.argv[2] if len(sys.argv)>2 else "1234"
    # 1. Koch island in E^2 (level 3: 2048 edges)
    if "1" in only:
        P=koch(3); W=World(2,[seg(a,b) for a,b in zip(P,P[1:]+P[:1])]); W.inside=lambda u:inpoly(P,u)
        qs=P[:]; rnd.shuffle(qs); run(W,"Koch island E^2",qs,D2,P[::16],rnd,F(1,64*8))
    # 2. E^2: square minus the points (+-2^-j, -+4^-j) (4 rotated copies) accumulating at 0, and minus random points/needles
    if "2" in only:
        pc=[seg((-1,-1),(1,-1)),seg((1,-1),(1,1)),seg((1,1),(-1,1)),seg((-1,1),(-1,-1)),pt((0,0))]; q0=[(F(0),F(0))]
        for j in range(2,22):
            for sx in (1,-1):
                for sy in (1,-1):
                    for a in ((sx*F(1,2**j),sy*F(1,4**j)),(sx*F(1,4**j),sy*F(1,2**j))): pc.append(pt(a)); q0.append(a)
        for _ in range(40):
            a=(F(rnd.randint(-900,900),1000),F(rnd.randint(-900,900),1000)); b=add(a,(F(rnd.randint(-90,90),1000),F(rnd.randint(-90,90),1000)))
            pc.append(seg(a,b)); q0+= [a,b]
        W=World(2,pc); W.inside=lambda u:all(abs(c)<1 for c in u); q1=q0[:]; h=q1[1:]; rnd.shuffle(h)
        run(W,"square minus accumulating points and needles E^2",[q0[0]]+h,D2,q0[:12]+q0[-12:]+[(F(1),F(1,3)),(F(-1),F(1,3)),(F(1,3),F(1)),(F(1,3),F(-1))],rnd,F(1,64))
    # 3. random voxel solid in E^3 (complement cubes), contacts at lattice corners
    if "3" in only:
        m=5; full=set()
        for c in itertools.product(range(-1,m+1),repeat=3):
            if any(x in(-1,m) for x in c) or rnd.random()<.42: full.add(c)
        W=World(3,[cube(c) for c in sorted(full)]); W.inside=lambda u:all(0<x<m for x in u)
        qs=[tuple(map(F,c)) for c in itertools.product(range(0,m+1),repeat=3)]; rnd.shuffle(qs)
        run(W,"random voxel solid E^3",qs,D3,qs[:60],rnd,F(1,16))
    # 4. E^3: cube minus random crossing needles and points; contacts at needle ends/crossings/interior points
    if "4" in only:
        pc=[]; q=[]
        for i in range(3):
            for s in (-1,1):
                f=[[F(s) if k==i else None for k in range(3)] for _ in range(4)]
                o=[k for k in range(3) if k!=i]
                for v,(a,b) in zip(f,((-1,-1),(-1,1),(1,-1),(1,1))): v[o[0]],v[o[1]]=F(a),F(b)
                pc.append(Poly(f,[basis(3)[k] for k in o]))
        for _ in range(25):
            c=tuple(F(rnd.randint(-800,800),1000) for _ in range(3)); q.append(c)
            for _ in range(rnd.randint(1,4)):
                v=tuple(F(rnd.randint(-120,120),1000) for _ in range(3))
                pc.append(seg(sub(c,v),add(c,v)) if rnd.random()<.6 else seg(c,add(c,v)))
        W=World(3,pc); W.inside=lambda u:all(abs(c)<1 for c in u)
        run(W,"cube minus needle stars E^3",q,D3,q+[(F(1),F(1,3),F(1,5)),(F(-1),F(1,3),F(1,5)),(F(1,3),F(1),F(1,5)),(F(1,3),F(-1),F(1,5)),(F(1,3),F(1,5),F(1)),(F(1,3),F(1,5),F(-1))],rnd,F(1,64))
