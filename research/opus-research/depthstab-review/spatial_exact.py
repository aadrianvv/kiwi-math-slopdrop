"""Exact checks in any dimension d for finitely supported P (integer data; feasibility decided by z3 over the rationals).
Pi(P)   = min over covers of R^d by d+1 open halfspaces of the largest mass (Lemma 3; valid if Pi<1/d), cross-checked for d=3
          by an independent exact evaluation of the closed-halfspace depth at all vertices of the plane arrangement;
dist(P) = min over covers of sum_i (1/(d+1)-P(V_i))_+ .
A cover by essential halfspaces f_i>0 can be scaled so that sum f_i = 1."""
import itertools, random, sys
from fractions import Fraction as F
import numpy as np, z3
def feasible(pts,sets,cache={}):
    key=(tuple(pts),tuple(sorted(sets)))
    if key in cache: return cache[key]
    d=len(pts[0]); s=z3.Solver(); f=[[z3.Real(f"a{i}_{k}") for k in range(d+1)] for i in range(len(sets))]
    ev=lambda g,p:sum(g[k]*p[k] for k in range(d))+g[d]
    for g,S in zip(f,sets):
        for j,p in enumerate(pts): s.add(ev(g,p)>0 if S>>j&1 else ev(g,p)<=0)
    if len(sets)>1:
        for k in range(d): s.add(sum(g[k] for g in f)==0)
        s.add(sum(g[d] for g in f)==1)
    r=s.check(); assert r!=z3.unknown; cache[key]=(r==z3.sat); return cache[key]
def solve(pts,w,maxcalls=20000):
    d=len(pts[0]); n=len(pts); T=sum(w); full=(1<<n)-1
    H=[S for S in range(1,full) if feasible(pts,[S])]
    m=lambda S:sum(w[j] for j in range(n) if S>>j&1)
    ms=np.array([m(S) for S in range(full+1)])
    C=np.array(list(itertools.combinations(H,d+1)),dtype=np.int64)
    C=C[np.bitwise_or.reduce(C,axis=1)==full]
    M=ms[C].max(axis=1); cost=np.zeros(len(C),dtype=np.int64); ok=np.ones(len(C),bool)
    for i in range(d+1):
        o=np.zeros(len(C),dtype=np.int64)
        for j in range(d+1):
            if j!=i: o|=C[:,j]
        V=C[:,i]&~o; cost+=np.maximum(0,T-(d+1)*ms[V])
    def first(key):
        for c,k in enumerate(np.argsort(key,kind='stable')):
            if c>maxcalls: return None
            if feasible(pts,[int(x) for x in C[k]]): return int(key[k])
    return T,first(M),first(cost)           # T, T*Pi, (d+1)T*dist
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
dot=lambda a,b:a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
neg=lambda a:(-a[0],-a[1],-a[2])
def depth3(pts,w,x):                         # x=(X,Y,Z,W) homogeneous, W>0; every open cell has a flag (ray, edge, side)
    v=[tuple(p[k]*x[3]-x[k] for k in range(3)) for p in pts]; at=sum(a for a,u in zip(w,v) if not any(u))
    v=[(u,a) for u,a in zip(v,w) if any(u)]; N=[u for u,_ in v]+[(1,0,0),(0,1,0),(0,0,1)]; best=None; seen=set()
    for a,b in itertools.combinations(N,2):
        u=cross(a,b)
        if not any(u): continue
        g=np.gcd.reduce([abs(t) for t in u]) if max(map(abs,u))<2**62 else 1
        u=tuple(t//int(g) for t in u)
        for u0 in (u,neg(u)):
            if u0 in seen: continue
            seen.add(u0); inc=[c for c in N if dot(c,u0)==0]
            for c in inc:
                e=cross(u0,c)
                for u1 in (e,neg(e)):
                    for u2 in (c,neg(c)):
                        t=at
                        for y,q in v:
                            s=dot(y,u0) or dot(y,u1) or dot(y,u2)
                            if s>0: t+=q
                        if best is None or t<best: best=t
    return at if best is None else best
def det3(a,b,c): return dot(a,cross(b,c))
def Pi3(pts,w):
    P=set()
    for a,b,c in itertools.combinations(pts,3):
        n=cross([b[k]-a[k] for k in range(3)],[c[k]-a[k] for k in range(3)])
        if any(n):
            g=int(np.gcd.reduce([abs(t) for t in n])); n=tuple(t//g for t in n); n=max(n,neg(n)); P.add((n,dot(n,a)))
    X={tuple(p)+(1,) for p in pts}
    for (a,p),(b,q),(c,r) in itertools.combinations(sorted(P),3):
        W=det3(a,b,c)
        if W:
            s=[p*i+q*j+r*k for i,j,k in zip(cross(b,c),cross(c,a),cross(a,b))]+[W]
            if W<0: s=[-t for t in s]
            g=int(np.gcd.reduce([abs(t) for t in s])); X.add(tuple(t//g for t in s))
    return max(depth3(pts,w,x) for x in X)
def sharp(d,N):   # eta=1/N ; weights times 2(d+1)N
    pad=lambda *a:tuple(a)+(0,)*(d-2)
    pts=[pad(-4,4),pad(4,4),pad(0,-4),pad(-1,0),pad(1,0)]+[tuple(4*int(k==i) for k in range(d)) for i in range(2,d)]
    h=N+d+1; return pts,[h,h,2*(d+1)**2,2*(N-d*(d+1)),2*(N-d*(d+1))]+[2*h]*(d-2)
if __name__=="__main__":
    for d,N in ((2,45),(2,100),(2,1000),(3,84),(3,100),(3,1000)):
        pts,w=sharp(d,N); T,p,c=solve(pts,w); eta=F(p,T)-F(1,d+1); di=F(c,(d+1)*T)
        x=Pi3(pts,w) if d==3 and N==100 else None
        print(f"sharp example d={d}: eta={eta} (expected 1/{N}), dist={di}, dist/eta={di/eta}"+(f", Pi by direct depth {F(x,T)} = {F(p,T)}" if x is not None else "")); sys.stdout.flush()
    random.seed(7); lo,hi,near,bad,cnt,big=9,0,0,0,0,0
    for t in range(int(sys.argv[1]) if len(sys.argv)>1 else 24):
        n=random.choice([5,6,6]) ; pts=set()
        while len(pts)<n: pts.add(tuple(random.randint(-4,4) for _ in range(3)))
        pts=sorted(pts); w=[random.randint(1,3)*4+random.randint(0,3) for _ in pts]
        T,p,c=solve(pts,w); x=Pi3(pts,w); cnt+=1
        if 3*x>=T:                                 # eta>=1/12: covers need not have 4 members; only the general bounds
            big+=1; bad+=(p is not None and p<x); continue
        e=4*p-T; near+=1; good=(x==p) and 0<=e<=c<=6*e; bad+=not good
        if e: lo=min(lo,F(c,e)); hi=max(hi,F(c,e))
        if not good: print("BAD",pts,w,T,p,x,c)
    print(f"random d=3: {cnt} measures, {near} with eta<1/12, {bad} violations, dist/eta in [{float(lo):.4f},{float(hi):.4f}]")
