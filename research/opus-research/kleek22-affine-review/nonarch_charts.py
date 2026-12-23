#!/usr/bin/env python3
"""Exact test of Lemmas 4-7 and Prop. 8 over a genuinely non-archimedean ordered field: Q(t), t a positive infinitesimal
(order = sign for all small t>0; standard part = value at t=0).  Then the transfer of Cor. 9 is imitated: the chart found
over Q(t) is checked to cover the real tuples U(10^-j) with a common weight bound.
usage: nonarch_charts.py n k s count seed       N = k(n+1)+s.  Needs python-flint."""
import sys, random, itertools
from collections import Counter
from flint import fmpq_poly, fmpq
class F:
    __slots__=("a","b")
    def __init__(s,a,b=None):
        if not isinstance(a,fmpq_poly): a=fmpq_poly([a])
        if b is None: b=fmpq_poly([1])
        elif a==0: b=fmpq_poly([1])
        else:
            g=a.gcd(b); a//=g; b//=g
        s.a=a; s.b=b
    def __add__(s,o): o=c(o); return F(s.a*o.b+o.a*s.b,s.b*o.b)
    __radd__=__add__
    def __neg__(s): return F(-s.a,s.b)
    def __sub__(s,o): return s+(-c(o))
    def __rsub__(s,o): return c(o)-s
    def __mul__(s,o): o=c(o); return F(s.a*o.a,s.b*o.b)
    __rmul__=__mul__
    def __truediv__(s,o): o=c(o); assert o.a!=0; return F(s.a*o.b,s.b*o.a)
    def sg(s): return 0 if s.a==0 else (1 if (low(s.a)[1]>0)==(low(s.b)[1]>0) else -1)
    def val(s): return 10**9 if s.a==0 else low(s.a)[0]-low(s.b)[0]
    def fin(s): return s.val()>=0
    def unit(s): return s.val()==0
    def std(s):
        assert s.fin(); return fmpq(0) if s.val()>0 else low(s.a)[1]/low(s.b)[1]
    def at(s,x): return s.a(x)/s.b(x)
    def __abs__(s): return -s if s.sg()<0 else s
def low(p):
    for i,x in enumerate(p.coeffs()):
        if x!=0: return i,x
def c(x): return x if isinstance(x,F) else F(x)
def lt(x,y): return (y-x).sg()>0
T=F(fmpq_poly([0,1])); O=F(0); I1=F(1)
def det(M):
    M=[r[:] for r in M]; m=len(M); d=I1
    for j in range(m):
        p=next((i for i in range(j,m) if M[i][j].sg()),None)
        if p is None: return O
        if p!=j: M[p],M[j]=M[j],M[p]; d=-d
        d=d*M[j][j]
        for i in range(j+1,m):
            if M[i][j].sg():
                q=M[i][j]/M[j][j]; M[i]=[x-q*y for x,y in zip(M[i],M[j])]
    return d
def solve(cols,vs):                      # coordinates of each v in vs in the basis cols
    m=len(cols); A=[[cols[j][i] for j in range(m)]+[v[i] for v in vs] for i in range(m)]
    for j in range(m):
        p=next(i for i in range(j,m) if A[i][j].sg()); A[j],A[p]=A[p],A[j]
        q=A[j][j]; A[j]=[x/q for x in A[j]]
        for i in range(m):
            if i!=j and A[i][j].sg(): q=A[i][j]; A[i]=[x-q*y for x,y in zip(A[i],A[j])]
    return [[A[i][m+l] for i in range(m)] for l in range(len(vs))]
def kernel(V):                           # a nontrivial relation among the vectors V, or None
    m=len(V); A=[[v[i] for v in V] for i in range(len(V[0]))]; piv=[]; r=0
    for j in range(m):
        p=next((i for i in range(r,len(A)) if A[i][j].sg()),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]; q=A[r][j]; A[r]=[x/q for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][j].sg(): q=A[i][j]; A[i]=[x-q*y for x,y in zip(A[i],A[r])]
        piv.append(j); r+=1
        if r==len(A): break
    f=next((j for j in range(m) if j not in piv),None)
    if f is None: return None
    x=[O]*m; x[f]=I1
    for i,j in enumerate(piv): x[j]=-A[i][f]
    return x
def sphere(a):
    q=sum((x*x for x in a),O); return [2*x/(q+1) for x in a]+[(q-1)/(q+1)]
def maxabs(v): 
    m=O
    for x in v:
        if lt(m,abs(x)): m=abs(x)
    return m
def sample(n,N,rng,rep):
    """near-degenerate tuples on the unit sphere of Q(t)^n (distinct points => convex position)"""
    while True:
        U=[]
        def small(): return F(fmpq(rng.randint(-3,3),rng.randint(1,2)))*rng.choice([T,T,T*T,T*T*T])
        def new(): return [F(fmpq(rng.randint(-4,4),rng.randint(1,3))) for _ in range(n-1)]
        A=[]
        while len(A)<N:
            z=rng.random()
            if not A or z<.3: a=new()
            elif z<.7: a=[x+small() for x in rng.choice(A)]
            else:                           # antipode, exact or perturbed
                b=rng.choice(A); q=sum((x*x for x in b),O)
                if q.val()!=0: continue
                a=[-(x/q) for x in b]
                if rng.random()<.6: a=[x+small() for x in a]
            u=sphere(a)
            if any(all((x-y).sg()==0 for x,y in zip(u,w)) for w in U) : continue
            A.append(a); U.append(u)
        if rep:
            for _ in range(rng.randint(1,N//2)): U[rng.randrange(N)]=U[rng.randrange(N)][:]
        H=[[I1]+u for u in U]
        G=barbasis(H)
        # 0 interior to conv of the standard parts (so that (2.1) holds up to the factor): test 0 with random directions
        ok=G is not None
        for _ in range(60):
            if not ok: break
            v=[rng.randint(-5,5) for _ in range(n)]
            if any(v) and max(sum(x.std()*y for x,y in zip(u,v)) for u in U)<=0: ok=False
        if ok: return H,G
def barbasis(H):
    G=[]
    n1=len(H[0])
    for i in rng.sample(range(len(H)),len(H)):
        V=[[F(x.std()) for x in H[j]] for j in G+[i]]
        if kernel(V) is None: G.append(i)
        if len(G)==n1: return G
def shortest_cycle(out):
    best=None
    for v in out:
        par={v:None}; q=[v]; found=None
        while q and not found:
            nq=[]
            for x in q:
                for y in out[x]:
                    if y==v: found=x; break
                    if y not in par: par[y]=x; nq.append(y)
                if found: break
            q=nq
        if found:
            p=[found]
            while par[p[-1]] is not None: p.append(par[p[-1]])
            if best is None or len(p)<len(best): best=p[::-1]
    return best
def lemma7(H,W):
    n1=len(H[0]); cnt.update(["lemma7"]); best=None; dep=None
    for B in itertools.combinations(W,n1):
        if not det([H[b] for b in B]).unit(): continue
        C=[y for y in W if y not in B]; dC=abs(det([H[y] for y in C]))
        if dC.sg()==0:
            if dep is None: dep=(list(B),C)
            continue
        be=solve([H[y] for y in C],[H[b] for b in B])
        if all(not maxabs(r).fin() for r in be):          # all pivots infinite: check the exchange of Lemma 7
            ka=solve([H[b] for b in B],[H[y] for y in C]); out={}
            for i,b in enumerate(B): 
                m=maxabs(be[i]); out[("x",i)]=[("y",j) for j in range(n1) if (be[i][j]/m).std()!=0]
            for j in range(n1): out[("y",j)]=[("x",i) for i in range(n1) if ka[j][i].std()!=0]
            cy=shortest_cycle(out); J=[i for z,i in cy if z=="x"]; I=[i for z,i in cy if z=="y"]
            assert all(len([1 for w in out[v] if w in cy])==1 for v in cy)     # no chords
            assert det([[ka[j][i] for i in J] for j in I]).unit()
            assert not det([[be[i][j] for j in I] for i in J]).fin()
            B2=[b for i,b in enumerate(B) if i not in J]+[C[j] for j in I]; C2=[y for y in W if y not in B2]
            d2=abs(det([H[y] for y in C2])); assert det([H[b] for b in B2]).unit() and not (d2/dC).fin()
            cnt.update([f"exchange l={len(J)}"])
        if best is None or lt(best[0],dC): best=(dC,list(B),C,be)
    if dep:
        B,C=dep; x=kernel([H[y] for y in C]); m=maxabs(x); cnt.update(["7(a)"]); return B,C,[(None,[z/m for z in x])]
    _,B,C,be=best; fin=[(b,be[i]) for i,b in enumerate(B) if maxabs(be[i]).fin()]
    assert fin, "Lemma 7 fails"
    cnt.update(["7(b)"]+(["unique finite pivot"] if len(fin)==1 else [])); return B,C,fin
def chart(H,B,S,bl):
    """bl = [(T,pivot or None,beta)] in order T_1..T_{k-1}.  Returns (type, relation rows, h, weights)."""
    N=len(H); e=[I1]+[O]*(len(H[0])-1); rows=[]; lam={}
    col=lambda v,b: [x+y for x,y in zip(v,b)]
    def fromal(al): 
        for b,a in zip(B,al): h[b]=a.sg(); lam[b]=abs(a) if a.sg() else I1
    def weights():
        for T_,w,be in reversed(bl):
            for y,a in zip(T_,be): lam[y]=I1 if not a.sg() else abs(a)*(lam[w] if w is not None else 1)
    h={}; zm={}; HB=[H[b] for b in B]
    if S:
        case="s>=1"; v=S[0]; fromal(solve(HB,[col(e,H[v])])[0]); h[v]=-1
        for i in S: lam[i]=I1
        weights(); zm={v:1}; val=-1; j0=len(bl)
    else:
        al=solve(HB,[e])[0]; neg=[i for i,a in enumerate(al) if a.sg()<0]
        nop=[j for j,(T_,w,be) in enumerate(bl) if w is None]
        c3=[j for j,(T_,w,be) in enumerate(bl) if w in B and al[B.index(w)].sg()>0]
        if neg: case="1"; fromal(al); weights(); zm={B[neg[0]]:1}; val=-1; j0=len(bl)
        elif nop:
            case="2"; j=j0=nop[0]; T_,w,be=bl[j]; y0=next(i for i,a in enumerate(be) if a.sg()>0); y1=next(i for i,a in enumerate(be) if a.sg()<0)
            y0,y1=rng.choice([(y0,y1),(y1,y0)])
            fromal(solve(HB,[col(e,[abs(be[y0])*x for x in H[T_[y0]]])])[0]); h[T_[y0]]=-1; weights(); zm={T_[y0]:1,T_[y1]:1}; val=-1
        elif c3:
            j=j0=c3[0]; T_,w,be=bl[j]; ib=B.index(w); n1=len(B); case="3" if al[ib].unit() else "3 (alpha_b infinitesimal)"
            y0=next(i for i,a in enumerate(be) if not lt(a,F(fmpq(1,n1)))); y1=next(i for i,a in enumerate(be) if a.sg()<0)
            ka=solve(HB,[H[T_[y0]]])[0]; D=fmpq(1)
            while lt(F(fmpq(1,2)),abs(D*be[y0]*ka[ib])): D/=2
            ab=al[ib]/(1-D*be[y0]*ka[ib]); a2=[ab if i==ib else al[i]+D*be[y0]*ab*ka[i] for i in range(n1)]
            fromal(a2); h[T_[y0]]=-D; weights(); zm={T_[y0]:1,T_[y1]:1}; val=-D
        else:
            case="4"; fromal(al); weights(); m=sum(a.sg()>0 for a in al)
            assert 2<=m<=len(B)-1; case=f"4 -> II_{m}"
            assert all(w not in B or al[B.index(w)].sg()==0 for _,w,_ in bl); val=None
    for T_,w,be in bl:
        r={y:-a.sg() for y,a in zip(T_,be)}
        if w is not None: r[w]=1
        rows.append(r)
    ev=lambda r:[sum((c(q)*lam[i]*H[i][l] for i,q in r.items()),O) for l in range(len(e))]
    assert len(lam)==N and all(l.sg()>0 and l.fin() for l in lam.values())
    assert all(x.sg()==0 for r in rows for x in ev(r)) and all((x-y).sg()==0 for x,y in zip(ev(h),e))
    M=[[F(r.get(i,0)) for i in range(N)] for r in rows+[h]]; assert kernel(M) is None      # rank k
    if val is not None:                                                                     # vector z^-
        for T_,w,be in reversed(bl[:j0]):
            if w is not None: zm[next(y for y,a in zip(T_,be) if a.sg()>0)]=zm.get(w,0)
        assert all(sum(q*zm.get(i,0) for i,q in r.items())==0 for r in rows) and sum(fmpq(q)*zm.get(i,0) for i,q in h.items())==val<0
    # transfer: same chart, weights lambda(t0), real t0 = 10^-j
    c0=2*max(l.std() for l in lam.values())+1
    for j in (30,60):
        x=fmpq(1,10**j); assert all(0<l.at(x)<=c0 for l in lam.values())
    return case
def prop8(H,G,k,s):
    n1=len(H[0]); N=len(H); R=list(range(N)); bl=[]
    for _ in range(k-1 if s else k-2):
        X=rng.sample([i for i in R if i not in G],n1+1); x=kernel([H[i] for i in X]); m=maxabs(x)
        p=next(i for i in range(n1+1) if (abs(x[i])-m).sg()==0); w=X[p]
        T_=[i for i in X if i!=w]; bl.append((T_,w,[-x[i]/x[p] for i in range(n1+1) if i!=p])); R=[i for i in R if i not in T_]
    if s: cnt.update([chart(H,G,[i for i in R if i not in G],bl)]); return
    if k==1: return
    B,C,ps=lemma7(H,R)
    for w,be in ps: cnt.update([chart(H,B,[],bl+[(C,w,be)])])
if __name__=="__main__":
    n,k,s,count,seed=map(int,sys.argv[1:6]); rng=random.Random(seed); cnt=Counter()
    for _ in range(count):
        H,G=sample(n,k*(n+1)+s,rng,bool(s) and rng.random()<.7); prop8(H,G,k,s)
    print(f"n={n} N={k*(n+1)+s}: {count} tuples over Q(t), all charts verified exactly  OK\n  ",dict(sorted(cnt.items())))
