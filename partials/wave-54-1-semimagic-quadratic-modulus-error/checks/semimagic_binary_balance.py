#!/usr/bin/env python3
from random import Random
from semimagic_round_transport import rounding, reconstruct

def wt(v):
    return sum(i*a for i,a in enumerate(v))

def unit(m,k):
    return [int(i==k) for i in range(m)]

def spec(m):
    L=(m-1).bit_length()
    A=[1<<i for i in range(L)]
    non=[r for r in range(1,m) if r not in A]
    digits=[(m>>i)&1 for i in range(L)]
    if m==1<<L: digits[-1]=2
    G=[]
    for r in non:
        g=unit(m,r)
        for i,k in enumerate(A): g[k]-=(r>>i)&1
        G.append((g,9))
    for k in A[:-1]:
        g=unit(m,2*k)
        g[k],g[2*k]=2,-1
        G.append((g,27*m))
    g=[0]*m
    for k,b in zip(A,digits):g[k]=b
    G.append((g,9*m))
    assert all(wt(g)%m==0 for g,R in G)
    return A,non,digits,G

def coefficients(delta,sp):
    A,non,digits,G=sp; m=len(delta)
    y=[delta[k]+sum(delta[r] for r in non if r&k) for k in A]
    q,rem=divmod(wt(delta),m)
    assert rem==0
    z=[delta[r] for r in non]
    t=0
    x=[a-q*b for a,b in zip(y,digits)]
    for v in x[:-1]:
        t,rem=divmod(v+t,2)
        assert not rem
        z.append(t)
    assert x[-1]==-t
    z.append(q)
    assert len(z)==len(G)
    assert all(abs(q)<=R for q,(g,R) in zip(z,G))
    assert [sum(q*g[i] for q,(g,R) in zip(z,G)) for i in range(m)]==delta
    return z

def complete(C,m,d):
    n=len(C[0]); sp=spec(m)
    P=[0]+[2*n//m]*(m-1)
    r=(d-wt(P))%m
    if r:P[r]+=1
    Rq=[coefficients([P[r]-sum(C[r][i]) for r in range(m)],sp) for i in range(n)]
    Cq=[coefficients([P[r]-sum(C[r][i][j] for i in range(n)) for r in range(m)],sp) for j in range(n)]
    for k,(g,B) in enumerate(sp[-1]):
        N=[max(0,-v) for v in g]
        K=[N[r]+N[-r%m] for r in range(m)]
        for sign,H in [(1,[a+b for a,b in zip(g,K)]),(-1,K)]:
            assert min(H)>=0 and wt(H)%m==0
            active=[(r,h) for r,h in enumerate(H) if h]
            rq=[B+sign*v[k] for v in Rq]
            cq=[B+sign*v[k] for v in Cq]
            assert min(rq+cq)>=0 and sum(rq)==sum(cq)
            for i in range(n):
                for j in range(n):
                    q=min(rq[i],cq[j]); rq[i]-=q; cq[j]-=q
                    for r,h in active: C[r][i][j]+=q*h
            assert not any(rq+cq)
            for r,h in active:P[r]+=B*h
    assert sum(P)<=(m-1)*(2*n//m)+1+180*m*(m-1).bit_length()
    return P

if __name__=='__main__':
    rng=Random(942348); vectors=0
    for m in range(2,81):
        sp=spec(m)
        for _ in range(30):
            delta=[0,0]+[rng.randint(-9,9) for _ in range(m-2)]
            d=-wt(delta)%m
            if d>m//2:d-=m
            if abs(d)>9:continue
            delta[1]=d
            coefficients(delta,sp); vectors+=1
    tests=0
    for m in (2,3,4,5,7,8,11,16,19,32):
        for n in (1,2,3):
            for _ in range(2):
                d=rng.randrange(m)
                A=[[rng.randrange(m) for j in range(n)] for i in range(n)]
                for i in range(n-1):A[i][-1]=(d-sum(A[i][:-1]))%m
                for j in range(n):A[-1][j]=(d-sum(A[i][j] for i in range(n-1)))%m
                assert all(sum(l)%m==d for l in [*A,*zip(*A)])
                C=rounding(A,m); P=complete(C,m,d)
                assert reconstruct(C,P,m)==A
                tests+=1
    print(vectors,"signed residue-zero vectors and",tests,"entire matrices passed exactly")
