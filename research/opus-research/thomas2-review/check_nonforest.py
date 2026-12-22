#!/usr/bin/env python3
"""Independent check of (F2)-(F7) on NON-forest coordinate posets (the author's script only tests forests).
Points: level 0 = integers; level 1 = (a,b,q), a!=b level-0, with a,b < (a,b,q);
level 2 = ('T',x,y,q), x!=y level-1 points, above x, y and everything below them.
Moves: replace b by a fresh sibling, extended to everything above b.
(F7) support form: for y outside R, (1-g)du equals +-d'u' for a datum with strictly larger down-set.
Last line: ALL OK"""
import random, itertools
from collections import defaultdict
ctr=itertools.count(10**6)
def down(x):
    if isinstance(x,int): return {x}
    if x[0]=='T': return {x}|down(x[1])|down(x[2])
    return {x,x[0],x[1]}
def downs(S):
    r=set()
    for x in S: r|=down(x)
    return r
def le(y,x): return y in down(x)
def sib(b):
    if isinstance(b,int): return next(ctr)
    return b[:-1]+(next(ctr),)
class G:  # automorphism: swap p<->q (siblings), extended structurally
    def __init__(s,p,q): s.p,s.q=p,q
    def __call__(s,x):
        if x==s.p: return s.q
        if x==s.q: return s.p
        if isinstance(x,int): return x
        if x[0]=='T': return ('T',s(x[1]),s(x[2]),x[3])
        return (s(x[0]),s(x[1]),x[2])
def comp(fs):
    def f(x):
        for g in fs: x=g(x)
        return x
    return f
def act(f,u):
    r=defaultdict(int)
    for t,c in u.items(): r[tuple(map(f,t))]+=c
    return r
def sub(u,v):
    r=defaultdict(int,u)
    for t,c in v.items(): r[t]-=c
    return {t:c for t,c in r.items() if c}
def D(u,gs):
    for g in gs: u=sub(u,act(g,u))
    return {t:c for t,c in u.items() if c}
def isdatum(A,b,gs):
    cur=set(A)
    if len(set(b))<len(b) or not set(b)<=cur: return None
    for x,g in zip(b,gs):
        if g(x) in cur or any(not le(x,y) and g(y)!=y for y in cur): return None
        cur=cur|{g(y) for y in cur}
    assert downs(cur)==cur
    return cur
rng=random.Random(7); stats=defaultdict(int)
for it in range(6000):
    n=rng.randint(2,4); L0=list(range(n)); L1=[]; L2=[]
    for _ in range(rng.randint(1,3)): L1.append((*rng.sample(L0,2),rng.randint(0,1)))
    L1=list(set(L1))
    if len(L1)>1:
        for _ in range(rng.randint(0,2)): L2.append(('T',*rng.sample(L1,2),rng.randint(0,1)))
    A=downs(L0+L1+L2); L=sorted(A,key=str)
    u=defaultdict(int)
    for _ in range(rng.randint(1,6)): u[(rng.choice(L),rng.choice(L))]+=rng.choice([1,-1,2,3])
    u={t:c for t,c in u.items() if c}
    e=rng.randint(0,min(4,len(L))); b=rng.sample(L,e)
    gs=[G(x,sib(x)) for x in b]
    Ae=isdatum(A,b,gs); assert Ae is not None
    du=D(u,gs)
    for S in [S for r in range(e+1) for S in itertools.combinations(range(e),r)]:
        gS=comp([gs[i] for i in S])
        for y in A:
            z=gS(y); hit=any(le(b[s],y) for s in S)
            assert (z not in A) if hit else z==y
    for t in u:
        if not set(b)<=downs(t): assert not D({t:1},gs); stats['F3']+=1
    for c in A-set(b):
        g=G(c,sib(c)); J=[i for i in range(e) if not le(b[i],c)]
        bb=[b[i] for i in J]+[c]; gg=[gs[i] for i in J]+[g]
        assert isdatum(A,bb,gg) is not None
        assert sub(du,act(g,du))==D(u,gg); stats['F4']+=1
    bad=False
    for j in range(e):
        if any(le(b[j],b[l]) for l in range(j+1,e)):
            bad=True; assert du==D(u,gs[:j]+gs[j+1:]); stats['F5']+=1
    if bad: continue
    def flip(u,A,b,gs,j):
        g=gs[j]                       # involution
        return act(g,u),{g(y) for y in A},[g(x) for x in b],[ (lambda h:comp([g,h,g]))(gs[i]) for i in range(j)]+gs[j:]
    dn=downs(b); R=set()
    for r in range(e+1):
        for S in itertools.combinations(range(e),r):
            gS=comp([gs[i] for i in S]); R|={gS(y) for y in dn}
            v,B,bb,hh,sg=u,A,b,gs,1
            for s in reversed(S):
                v,B,bb,hh=flip(v,B,bb,hh,s); sg=-sg
                assert isdatum(B,bb,hh)==Ae
                assert {t:sg*c for t,c in D(v,hh).items()}==du; stats['F6 iterated']+=1
            assert B=={gS(y) for y in A} and bb==[gS(y) for y in b]
            for y in B-downs(bb):     # F7 for this S
                g=G(y,sib(y)); J=[i for i in range(e) if not le(bb[i],y)]
                b2=[bb[i] for i in J]+[y]; h2=[hh[i] for i in J]+[g]
                assert isdatum(B,b2,h2) is not None
                assert downs(b2)>downs(bb)
                assert {t:sg*c for t,c in D(v,h2).items()}==sub(du,act(g,du)); stats['F7']+=1
    assert downs(R)==R and R<=Ae
print(dict(stats)); print("ALL OK")
