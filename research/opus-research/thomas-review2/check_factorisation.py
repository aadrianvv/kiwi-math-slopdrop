#!/usr/bin/env python3
"""Independent check of Theorem B, Steps 1 and 2 (second referee).
Elements of prod_{|A|<=N} Phi are FUNCTIONS on finite sets of rationals; the order embeddings e_I and r_S are actual
piecewise linear maps Q->Q (exact Fractions).  Equality is tested on random sets A of actual rationals (including sets
through the points of C and points very near to them), canonicity by comparing sets of equal type.
Groups: S3 and S4 (nonabelian), different group for every |A|."""
import itertools, random, sys, bisect
from fractions import Fraction as F
sys.setrecursionlimit(100000)
def perms(n): return list(itertools.permutations(range(n)))
def mul(a,b): return tuple(a[i] for i in b)
def inv(a):
    r=[0]*len(a)
    for i,x in enumerate(a): r[x]=i
    return tuple(r)
def ident(n): return tuple(range(n))
def plmap(pairs):
    """increasing piecewise linear map through the given (x,y) pairs, slope 1 outside"""
    xs=[p[0] for p in pairs]; ys=[p[1] for p in pairs]
    assert all(xs[i]<xs[i+1] and ys[i]<ys[i+1] for i in range(len(xs)-1)), pairs
    def f(q):
        if not xs: return q
        i=bisect.bisect_right(xs,q)
        if i==0: return q-xs[0]+ys[0]
        if i==len(xs): return q-xs[-1]+ys[-1]
        a,b,c,d=xs[i-1],xs[i],ys[i-1],ys[i]
        return c+(q-a)*(d-c)/(b-a)
    return f
def typ(A,C):
    return tuple(p in A for p in C), tuple(sum(1 for q in A if bisect.bisect_left(C,q)==g and q not in C) for g in range(len(C)+1))
def run(nc,ncp,N,deg,rnd):
    C=sorted(rnd.sample([F(i) for i in range(1,40)],nc+ncp)); c=sorted(rnd.sample(C,nc)); Cp=[p for p in C if p not in c]
    G={k:perms(deg[k]) for k in range(N+1)}; memo={}
    def y(A):
        k=(len(A),typ(A,C)); return memo.setdefault(k,rnd.choice(G[len(A)]))
    def pull(x,e): return lambda A,x=x,e=e: x(frozenset(e(q) for q in A))
    def cached(x):
        m={}
        def f(A):
            if A not in m: m[A]=x(A)
            return m[A]
        return f
    gapsize=min([C[i+1]-C[i] for i in range(len(C)-1)]+[F(1)])
    d=gapsize/3
    # sample sets
    pool=[p for p in C]+[p+d*F(rnd.randint(1,299),100) for p in C for _ in range(3)]+[p-d*F(rnd.randint(1,50),100) for p in C]+[p+d/1000 for p in C]
    S=[frozenset(rnd.sample(pool,rnd.randint(0,N))) for _ in range(250)]
    S+=[frozenset(A) for k in range(N+1) for A in itertools.combinations(C,k)][:150]
    def eI(I):
        # fix c u I, move p in C\(cuI) to the right, gap (p_i,p_{i+1}) stays inside itself
        prs=[]
        fixed=set(c)|set(I)
        prs.append((C[0]-1,C[0]-1))
        for i,p in enumerate(C):
            prs.append((p,p if p in fixed else p+d))
        prs.append((C[-1]+1,C[-1]+1))
        # points of the gap left of a moved p must stay left of p : need a break point just before p -> impossible for a
        # continuous map; use the discontinuous embedding instead
        def f(q):
            i=bisect.bisect_right(C,q)
            if i==0: return q
            p=C[i-1]; hi=C[i] if i<len(C) else None
            if p in fixed: return q
            if hi is None: return q+d
            return p+d+(q-p)*(hi-p-d)/(hi-p)          # [p,hi) -> [p+d,hi)
        return f
    factors=[]; x=y
    for k in range(N+1):
        for A in S:
            if sum(1 for p in A if p in Cp)<k: assert x(A)==ident(deg[len(A)])
        ys=[]
        for I in itertools.combinations(Cp,k):
            z=cached(pull(x,eI(I))); ys.append((I,z))
        def newx(A,x=x,ys=ys):
            v=x(A)
            for I,z in ys: v=mul(v,inv(z(A)))
            return v
        factors.append(ys); x=cached(newx)
    for A in S: assert x(A)==ident(deg[len(A)])
    nth=0
    for ys in factors:
        for I,z in ys:
            st=sorted(set(c)|set(I)); mv=[p for p in C if p not in st]   # least elements of nonbase cells
            comp=lambda q: bisect.bisect_left(st,q)
            def rS(T):
                T=sorted(T)
                # cell u=[p,next) -> inside last cell of T u {base} in same component not right of it
                def f(q):
                    if q in st: return q
                    i=bisect.bisect_right(mv,q)-1
                    p=mv[i] if i>=0 and comp(mv[i])==comp(q) else None
                    lo=st[comp(q)-1] if comp(q)>0 else None
                    cand=[t for t in T if comp(t)==comp(q) and t<=q]
                    left=cand[-1] if cand else lo
                    # target cell = [left, r) (or (lo,r) for the base): squeeze component part [left,R) into it
                    rs=[m for m in C if (left is None or m>left)]; r=rs[0] if rs else None
                    nxT=[t for t in T if comp(t)==comp(q) and t>q]
                    R=nxT[0] if nxT else (st[comp(q)] if comp(q)<len(st) else None)
                    # increasing bijection [left,R) -> [left,r); infinite ends via x/(1+|x|)
                    if r==R: return q
                    if left is None:           # (-inf,R)->(-inf,r)
                        return q-(R-r) if R is not None else r-1/(1+q-r) if q>=r else q-1
                    if R is None: t=(q-left)/(1+q-left)
                    else: t=(q-left)/(R-left)
                    return left+t*(r-left)
                return f
            w=z
            Ts=sorted((T for s in range(N+1) for T in itertools.combinations(range(len(mv)),s)),key=lambda T:(len(T),sum(T)))
            for T in Ts:
                pts=[mv[i] for i in T]; th=cached(pull(w,rS(pts))); nth+=1
                E0=sorted(set(st)|set(pts)); assert len(E0)-nc<=2*N
                seen={}
                for A in S:                       # canonical over c u E0
                    kk=(len(A),typ(A,E0)); assert seen.setdefault(kk,th(A))==th(A)
                w=cached(lambda A,w=w,th=th: mul(w(A),inv(th(A))))
            for A in S: assert w(A)==ident(deg[len(A)])
    return nth
rnd=random.Random(5)
for nc,ncp,N,deg in [(0,3,1,(3,3)),(1,3,1,(2,4)),(0,3,2,(3,3,3)),(1,3,2,(2,3,4)),(2,3,2,(2,3,3)),(0,4,2,(1,3,4))]:
    t=[run(nc,ncp,N,deg,rnd) for _ in range(2)]
    print("|c|=%d |C\\c|=%d N=%d fibre groups S_%s: OK, %d factors, each canonical over c + at most 2N points"%(nc,ncp,N,deg,t[0]),flush=True)
