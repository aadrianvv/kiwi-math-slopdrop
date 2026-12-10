"""Finite exact audits of the algebra in the asymptotic proof."""
from itertools import product, combinations

def add(A,B,p):
    return {i:x for i in A.keys()|B.keys() if (x:=(A.get(i,0)+B.get(i,0))%p)}
def scale(A,t,p):
    return {i:x for i,a in A.items() if (x:=a*t%p)}
def times(A,B,p):
    C={}
    for i,a in A.items():
        for j,b in B.items():
            if not (i&j):
                h=i|j
                C[h]=(C.get(h,0)+a*b)%p
    return {i:x for i,x in C.items() if x}
def proj_minus(G,i,j,p):
    H={}
    for S,a in G.items():
        if S>>j&1:
            if S>>i&1: continue
            U=(S^(1<<j))|(1<<i); a=-a
        else: U=S
        H[U]=(H.get(U,0)+a)%p
    return {i:x for i,x in H.items() if x}
def rank(A,p):
    rows=[list(r) for r in A];b={}
    for r in rows:
        for i in range(len(r)):
            a=r[i]
            if not a: continue
            if i not in b:
                v=pow(a,-1,p)
                b[i]=[x*v%p for x in r];break
            r=[(u-a*v)%p for u,v in zip(r,b[i])]
    return len(b)
def run(n,p):
    checks=0
    var=[{1<<i:1} for i in range(n)]
    for deg in range(n-1):
        supports=[sum(1<<i for i in C) for C in combinations(range(n),deg)]
        if p**len(supports)>10000: continue
        targets=[sum(1<<i for i in C) for C in combinations(range(n),deg+1)]
        for vals in product(range(p),repeat=len(supports)):
            G={i:v for i,v in zip(supports,vals) if v}
            T=[times(v,G,p) for v in var]
            for i,j in combinations(range(n),2):
                assert (T[i]==T[j]) == (not proj_minus(G,i,j,p))
            if G:
                r=rank([[x.get(t,0) for t in targets] for x in T],p)
                assert r>=n-deg
                S=next(iter(G))
                a,b=[i for i in range(n) if not(S>>i&1)][:2]
                z=S|(1<<a)|(1<<b)
                assert all(not times(times(v,v,p),G,p) for v in var)
                u=add(var[a],var[b],p)
                assert times(times(u,u,p),G,p).get(z)==2*G[S]%p
                if deg==n-2:
                    top=(1<<n)-1
                    mat=[[times(var[a],W,p).get(top,0) for W in T] for a in range(n)]
                    assert rank(mat,p)==r
            checks+=1
    print(n,p,checks)
for n in [2,3,4]:
    for p in [3,5]: run(n,p)
