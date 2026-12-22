#!/usr/bin/env python3
"""Sanity check (not part of the proof) of the two factorisation steps in Theorem B of PROOF.md.

An element of prod_{A in [Q]^{<=N}} S_3 that is canonical over a finite set C is a function on pairs
(A cap C, counts in the gaps of C).  Gaps and points of C are numbered 0..2m: even = gap, odd = point.
A finite set A is a sorted tuple of positions, odd positions used at most once.  c = every point in FIX.
We run Step 1 (split off y_I) and Step 2 (rounding) literally, and check that the residue is trivial
and that every factor is canonical over FIX plus at most 2N further points.
"""
import itertools, random, sys
S3=list(itertools.permutations(range(3))); E=(0,1,2)
mul=lambda a,b: tuple(a[b[i]] for i in range(3))
def inv(a):
    r=[0]*3
    for i,x in enumerate(a): r[x]=i
    return tuple(r)
def words(npos,N):
    out=[]
    for k in range(N+1):
        for w in itertools.combinations_with_replacement(range(npos),k):
            if all(not(w[i]==w[i+1] and w[i]%2) for i in range(k-1)): out.append(w)
    return out
def ncanon(x,W,keep,m):
    """is x canonical over the points in `keep` only? (positions merged between kept points)"""
    def ty(w):
        return tuple((p,) if p in keep else ('g',sum(1 for q in keep if q<p)) for p in w)
    d={}
    return all(d.setdefault(ty(w),x[w])==x[w] for w in W)
def run(m,N,fix,seed):
    rnd=random.Random(seed); npos=2*m+1; W=words(npos,N)
    y={w:rnd.choice(S3) for w in W}
    pts=[p for p in range(1,npos,2)]; mov=[p for p in pts if p not in fix]
    def pull(x,f): return {w:x[tuple(f(p) for p in w)] for w in W}
    nf=0
    for k in range(N+1):
        lev=lambda w: sum(1 for p in w if p in mov)
        assert all(y[w]==E for w in W if lev(w)<k)
        parts=[]
        for I in itertools.combinations(mov,k):
            stay=set(I)|set(fix)
            eI=lambda p: p if (p%2==0 or p in stay) else p+1   # removed point -> gap on its right
            z=pull(y,eI); parts.append(z)
            assert all(z[w]==E for w in W if not set(I)<=set(w))
            # cells: components of complement of `stay`, cut by C; nonbase cells labelled by their left end point
            def cell(p):  # p not in stay -> left end point (odd) or None for base
                l=(p if p%2 else p-1)
                return None if (l<0 or l in stay) else l
            Lam=[p for p in pts if p not in stay]
            sup=lambda w: frozenset(cell(p) for p in w if p not in stay)-{None}
            r=dict(z)
            Ss=sorted((S for s in range(N+1) for S in itertools.combinations(Lam,s)),key=lambda S:(len(S),sum(S)))
            for S in Ss:
                def rho(p,S=S):
                    if p in stay: return p
                    l=cell(p)
                    if l is None: return (p if p%2==0 else p+1)
                    lo=max([q for q in stay if q<l],default=-1)
                    c=[q for q in S if lo<q<=l]
                    return (max(c)+1) if c else lo+1        # gap just right of retained end point / base gap
                th=pull(r,rho); nf+=1
                assert ncanon(th,W,sorted(stay|set(S)|set()),m) or ncanon_half(th,W,stay,S)
                assert len(set(I)|set(S))<=2*N
                r={w:mul(r[w],inv(th[w])) for w in W}
                assert all(r[w]==E for w in W if sup(w)==frozenset(S))
            assert all(v==E for v in r.values())
        for z in parts: y={w:mul(y[w],inv(z[w])) for w in W}
        assert all(y[w]==E for w in W if lev(w)<=k)
    assert all(v==E for v in y.values())
    return nf
def ncanon_half(x,W,stay,S):
    d={}
    def ty(w):
        return tuple((p,) if p in stay else ('g',sum(1 for q in stay if q<p),sum(1 for q in S if q<=p)) for p in w)
    return all(d.setdefault(ty(w),x[w])==x[w] for w in W)
for m,N,fix in [(3,1,[]),(4,2,[]),(4,2,[3]),(5,2,[1,7]),(4,3,[]),(5,3,[5])]:
    for seed in range(3): n=run(m,N,fix,seed)
    print("m=%d N=%d fixed=%s: residue trivial, %d factors, all of bounded support"%(m,N,fix,n))
