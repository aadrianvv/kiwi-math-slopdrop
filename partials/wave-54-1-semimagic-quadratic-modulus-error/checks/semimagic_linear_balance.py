#!/usr/bin/env python3
from random import Random
from collections import Counter
from sympy import Matrix, Rational as Fr
from semimagic_round_transport import reconstruct
from semimagic_binary_balance import wt, unit, spec, coefficients

def floating(X,w,load,groups,cap):
    w=dict(w)
    while True:
        V=[v for v in X if 0<w[v]<1]
        if not V:return w
        h=Counter()
        for v in V:h.update(load[v])
        mats=[[load[v].get(key,0) for v in V] for key,val in h.items() if val>cap]
        if groups is not None:
            active={groups[v] for v in V}
            mats.extend([int(groups[v]==g) for v in V] for g in active)
        assert len(mats)<len(V)
        M=Matrix(mats) if mats else Matrix(0,len(V),[])
        D=M.nullspace()[0]
        t=min(((1-w[v])/d if d>0 else -w[v]/d)
              for v,d in zip(V,D) if d)
        for v,d in zip(V,D):w[v]+=t*d

def anchors(m):
    from math import isqrt
    a=isqrt(m-1)+1
    S=set(range(1,a))|set(range(a,m,a))|set(1<<k for k in range((m-1).bit_length()))
    T={r:((r,) if r in S else (r//a*a,r%a)) for r in range(1,m)}
    assert all(sum(T[r])==r and len(set(T[r]))==len(T[r]) and set(T[r])<=S for r in T)
    return S,T

def bounded_round(A,m):
    n=len(A); S,T=anchors(m)
    V=[(i,j,b) for i in range(n) for j in range(n) for b in range(m)]
    groups={v:v[:2] for v in V}
    weights={}
    for i,j,b in V:
        opts=Counter()
        for r in (b,(A[i][j]-b)%m):
            if r:
                for side,ind in ((0,i),(1,j)):
                    opts[side,ind,0,r]+=1
                    for t in T[r]:opts[side,ind,1,t]+=1
        weights[i,j,b]=opts
    W=floating(V,dict.fromkeys(V,Fr(1,m)),weights,groups,24)
    C=[[[0]*n for _ in range(n)] for _ in range(m)]
    for i in range(n):
        for j in range(n):
            sel=[b for b in range(m) if W[i,j,b]==1]
            assert len(sel)==1
            for r in (sel[0],(A[i][j]-sel[0])%m):
                if r:C[r][i][j]+=1
    return C

def complete(C,m,d):
    S,T=anchors(m); n=len(C[0]); u=Fr(2*n,m); uf=int(u)
    V=list(range(1,m)); Ff=floating(V,dict.fromkeys(V,u-uf),
                                    {r:Counter(T[r]) for r in V},None,2)
    F=[0]+[int(uf+Ff[r]) for r in V]
    for t in S:assert abs(sum(F[r]-u for r in V if t in T[r]))<=2
    r=(d-wt(F))%m
    if r:F[r]+=1
    baseG=[]
    for r in V:
        if r not in S:
            e=unit(m,r)
            for t in T[r]:e[t]-=1
            baseG.append((r,e,26))
    A,_,digits,raw=spec(m)
    # Restrict the binary basis from all colors to the anchor sublattice.
    K=[(r,g,27) for r,(g,R) in zip((r for r in V if r not in A),raw) if r in S]
    s=len(S); L=len(A)
    K+=[(None,g,81*s) for g,R in raw[-L:-1]]+[(None,raw[-1][0],27*s)]
    sp=(A,[r for r in V if r in S and r not in A],digits,[(g,R) for _,g,R in K])
    GS=baseG+K
    def coords(U):
        de=[f-v for f,v in zip(F,U)]
        assert max(map(abs,de))<=26
        y=[0]*m
        for r in V:
            for t in T[r]:y[t]+=de[r]
        assert max(map(abs,y))<=27
        z=[de[r] for r,g,B in baseG]+coefficients(y,sp)
        assert [sum(t*g[i] for t,(_,g,B) in zip(z,GS)) for i in range(m)]==de
        return z
    Rq=[coords([sum(C[r][i]) for r in range(m)]) for i in range(n)]
    Cq=[coords([sum(C[r][i][j] for i in range(n)) for r in range(m)]) for j in range(n)]
    P=F.copy()
    for k,(_,g,B) in enumerate(GS):
        N=[max(0,-v) for v in g]
        D=[N[r]+N[-r%m] for r in range(m)]
        for sign,H in [(1,[a+b for a,b in zip(g,D)]),(-1,D)]:
            active=[(r,h) for r,h in enumerate(H) if h]
            assert min(H)>=0 and wt(H)%m==0
            rq=[B+sign*v[k] for v in Rq]
            cq=[B+sign*v[k] for v in Cq]
            assert min(rq+cq)>=0 and sum(rq)==sum(cq)
            for i in range(n):
                for j in range(n):
                    q=min(rq[i],cq[j]); rq[i]-=q; cq[j]-=q
                    for r,h in active: C[r][i][j]+=q*h
            assert not any(rq+cq)
            for r,h in active:P[r]+=B*h
    assert sum(P)<=(m-1)*(2*n//m)+1+4300*m
    return P

if __name__=='__main__':
    rng=Random(625476); tests=0
    for m in (2,3,4,5,7,8,11,16,19,32,49):
        for n in (1,2,3):
            for _ in range(2):
                d=rng.randrange(m)
                A=[[rng.randrange(m) for j in range(n)] for i in range(n)]
                for i in range(n-1):A[i][-1]=(d-sum(A[i][:-1]))%m
                for j in range(n):A[-1][j]=(d-sum(A[i][j] for i in range(n-1)))%m
                assert all(sum(l)%m==d for l in [*A,*zip(*A)])
                C=bounded_round(A,m); P=complete(C,m,d)
                assert reconstruct(C,P,m)==A
                tests+=1
        print("checked modulus",m,flush=True)
    print(tests,"entire matrices passed exactly, including transport and Hall reconstruction")
