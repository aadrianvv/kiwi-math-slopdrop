# Additional finite checks for froberg-ci-12-rows.md

All code here is standalone pure Python 3.10+ with assertions enabled. The B pair reuses exactly the same F,V as froberg-ci-12.md, joining a target grade g in degree 63 with grade g−107 in degree 65. The two-row conditioned symmetric-square matrix uses binary entries in four variables with weights (1,76,62,0) modulo 97, row weights (0,24), column weights 24·(0,1,2,76,77,62,63). Entry (i,j) has monomials of grade column weight minus row weight with maximum exponent ≥12. The seeded linear congruential generator is advanced once per eligible tuple, row-major and within each entry ascending lex order, retaining a term if the state is less than 3·2³⁰ or it is a pure power. A source in summand j and column a has grade monomial weight plus row weight j plus column weight a; a target in summand {i,j} has grade monomial weight plus the two row weights. The three-row verification is the former 1009 fixture.

```python
def check_plane():
    def mono(n):
        return [(a,b,n-a-b) for a in range(n+1) for b in range(n-a+1)]
    p=1009
    R={(i,j,x):n for n,(i,j,x) in enumerate(
        (i,j,x) for i in range(3) for j in range(i,3) for x in mono(3))}
    s=63841
    F={}
    for i in range(3):
        for k in range(7):
            for x in mono(2):
                s=(1664525*s+1013904223)%(1<<32)
                F[i,k,x]=s%p
    H={}
    for j in range(3):
        for k in range(7):
            for x in mono(1):
                v=[0]*len(R)
                for i in range(3):
                    for y in mono(2):
                        z=tuple(a+b for a,b in zip(x,y))
                        v[R[min(i,j),max(i,j),z]]=F[i,k,y]
                for l in range(len(v)):
                    if v[l]==0: continue
                    if l not in H:
                        a=pow(v[l],-1,p)
                        H[l]=[a*u%p for u in v]
                        break
                    v=[(u-v[l]*w)%p for u,w in zip(v,H[l])]
    assert len(H)==len(R)==60
    print("three-row rank",len(H),flush=True)
check_plane()

def lists(a,b,m):
    return [1,a,b,0],[0,24],[x*24%m for x in [0,1,2,a,a+1,b,b+1]]
def groups(t,w,m,cut=0):
    G=[[] for _ in range(m)]
    for x in range(t+1):
        for y in range(t-x+1):
            for z in range(t-x-y+1):
                if max(x,y,z,t-x-y-z)>=cut:
                    G[(x+w[1]*y+w[2]*z)%m].append(x+(y<<6)+(z<<12))
    return G
def forms(w,r,c,m,seed=63841):
    D=groups(24,w,m,12)
    pure={24,24<<6,24<<12,0}
    F=[]
    for y in r:
        L=[]
        for x in c:
            P=[]
            for u in D[(x-y)%m]:
                seed=(1664525*seed+1013904223)%(1<<32)
                if u in pure or seed<3*(1<<30):P.append(u)
            L.append(P)
        F.append(L)
    return F
def rank(M):
    H={}
    for v in sorted(M,key=int.bit_count):
        while v:
            j=v.bit_length()-1
            if j not in H:
                H[j]=v
                break
            v^=H[j]
    return len(H)
def test(a,b,m,seed=63841):
    w,r,c=lists(a,b,m)
    F=forms(w,r,c,m,seed)
    print('basis',a,b,m,seed,[[len(y) for y in L]for L in F],flush=True)
    X=groups(37,w,m)
    Y=groups(61,w,m)
    t=n=0
    for g in range(m):
        R=[dict.fromkeys(Y[(g-u)%m],0)for u in (0,24,48)]
        h=0
        for j,y in enumerate(r):
            for k,x in enumerate(c):
                for v in X[(g-y-x)%m]:
                    for i in range(2):
                        for a0 in F[i][k]:
                            R[i+j][v+a0]^=1<<h
                    h+=1
        M=[v for D in R for v in D.values()]
        t+=rank(M);n+=h
        assert rank(M)==len(M)
    assert (t,n)==(124992,138320)
    print("conditioned two-row rank",t,n,flush=True)
test(76,62,97)

# Pure Python 3.10+. No random search or external package.
from itertools import product, permutations
from math import comb

def echelon(rows):
    piv = {}
    for x in rows:
        while x:
            j = x.bit_length() - 1
            if j not in piv:
                piv[j] = x
                break
            x ^= piv[j]
    return piv

def rank(rows):
    return len(echelon(rows))

def grade_lists(t, a, b, m, cutoff=0):
    # x1, x2, x3, x4, x5 weights 1,2,a,b,0; cutoff e restricts to I_t.
    L = [[] for i in range(m)]
    for x in range(t+1):
        for y in range(t-x+1):
            for z in range(t-x-y+1):
                u = x + (y<<7) + (z<<14)
                g = x + 2*y + a*z
                lo = cutoff if max(x,y,z)<cutoff else 0
                for w in range(lo,t-x-y-z+1):
                    L[(g+b*w)%m].append(u+(w<<21))
    return L

def cols(e,a,b,m):
    return [e*t%m for t in [1,2,4,a,2*a,b,2*b]]

def block(R,C,c,F,m,g,s):
    T = dict.fromkeys(R[g], 0)
    k = 0
    for a,L in zip(c,F):
        for y in C[(s-a)%m]:
            v = 1<<k
            for x in L:
                T[x+y] ^= v
            k += 1
    return list(T.values()),k


def gen(e,m,a,b,c,h,k=0,s=63841):
    D = 2*e-k
    F = []
    for ci in c:
        L = []
        for z in range(D+1):
            for w in range(D-z+1):
                for y in range(D-z-w+1):
                    x = (ci+h-a*z-b*w-2*y)%m
                    v = D-x-y-z-w
                    if v<0 or max(x,y,z,w)<e:
                        continue
                    s = (1664525*s+1013904223)%(1<<32)
                    if k==0:
                        take = (s<3*(1<<30)) or (v in (0,e) and max(x,y,z,w,v)==D-v)
                    else:
                        take = s >= 1<<31
                    if take:
                        L.append(x + (y<<7) + (z<<14) + (w<<21))
        F.append(L)
    return F


def Bpair(h=107,s=63841):
    e,m,a,b=12,181,53,39
    c=cols(e,a,b,m)
    F=gen(e,m,a,b,c,0);V=gen(e,m,a,b,c,h,2,s)
    def graded(t,cut=0):return grade_lists(t,a,b,m,cut)
    P,S=graded(65,e),graded(41,e)
    R,C=graded(63,e),graded(39,e)
    K,L=graded(17),graded(15)
    r=0;n=0
    from itertools import combinations
    import time
    start=time.time()
    for g in range(m):
        u=(g-h)%m
        H,l=block(P,S,c,F,m,u,u)
        Q,w=block(R,C,c,F,m,g,g)
        U,k=block(R,S,c,V,m,g,u)
        W=[x<<w for x in H]+[(x<<w)|y for x,y in zip(U,Q)]
        want=l+w-sum(len(K[(u-i-j)%m])+len(L[(g-i-j)%m])for i,j in combinations(c,2))
        rank0=rank(sorted(W,key=int.bit_count))
        if rank0!=want:
            raise AssertionError((g,want-rank0))
        n+=l+w;r+=rank0
        if g%30==29:print("g",g,r,n,round(time.time()-start,2),flush=True)
    assert (r,n)==(1410045,1617126)
    print("B pair",r,n,flush=True)
Bpair()

```
