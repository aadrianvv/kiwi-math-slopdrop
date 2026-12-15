from itertools import product, permutations
from collections import Counter
from math import comb, prod
from fractions import Fraction as F
from random import Random
rng=Random(290137)
def subs(s):
    return [tuple(x for i,x in enumerate(s) if (mask>>i)&1)
            for mask in range(1<<len(s))]
def cyclic(n):return [[(i+j)%n for j in range(n)] for i in range(n)]
S3=list(permutations(range(3)))
group=[[S3.index(tuple(a[b[i]] for i in range(3))) for b in S3] for a in S3]
loop=[[0,1,2,3,4],[1,0,3,4,2],[2,3,4,0,1],[3,4,1,2,0],[4,2,0,1,3]]
def checklatin(L):
    n=len(L)
    assert all(sorted(x)==list(range(n)) for x in L+list(zip(*L)))
def internal(L):
    checklatin(L)
    n=len(L)
    D=tuple(range(1,n))
    grids=[set(L[s][x] for x in D) for s in range(n)]
    choose=subs(D)
    allrows=subs(range(n)); latin=0
    for B in allrows:
        for U in choose:
            N=Counter(L[s][x] for s in B for x in U)
            for x in D:
                if x in U:continue
                E=set(L[s][x] for s in B)
                assert len(E)==len(B)
                for e in range(len(D)+1):
                    W0={y for y in range(n) if N[y]==e}
                    W1={y for y in range(n) if N[y]+int(y in E)==e}
                    for J in grids:
                        assert abs(len(J&W0)-len(J&W1))<=len(J&E)
                        latin+=1
    tests=experiments=0
    for A in allrows:
        for H in choose:
            X=Counter(L[s][x] for s in A for x in H)
            # independent inclusion in B' with probability 1/2;
            # each column in U with probability 1/d, u=1/(2d).
            for d in [2,3]:
                P=[Counter() for _ in range(n)]
                G=[Counter() for _ in range(n)]
                denom=2**len(A)*d**len(H)
                for B in subs(A):
                    R=set(A)-set(B)
                    Y=Counter(L[s][x] for s in R for x in H)
                    for U in subs(H):
                        N=Counter(L[s][x] for s in B for x in U)
                        w=(d-1)**(len(H)-len(U))
                        for y in range(n):
                            P[y][N[y]]+=w
                            G[y][N[y]]+=2*w*Y[y]
                        experiments+=1
                for y in range(n):
                    r=X[y]
                    for e in range(r+2):
                        # Exact damped binomial mass; zero also tested above support.
                        U0=(denom//(2*d)**r)*comb(r,e)*(2*d-1)**(r-e) if e<=r else 0
                        U1=(denom//(2*d)**(r-1))*r*comb(r-1,e)*(2*d-1)**(r-1-e) if e<r else 0
                        assert P[y][e]==U0
                        assert G[y][e]==U1
                        tests+=1
                    assert sum(P[y].values())==denom
                    assert sum(G[y].values())==r*denom
    return tests,experiments,latin
print("internal coefficient pairs, outcomes, spread toggles",
      [sum(c) for c in zip(*(internal(L) for L in [cyclic(4),cyclic(5),loop,group]))])
def replace():
    # test that retaining first occurrences and replacing repeat positions
    # by a uniform ordered sample from complement yields uniform injections.
    n=5;a=5
    counter=Counter()
    for raw in product(range(n),repeat=a):
        repeats=[i for i in range(a) if raw[i] in raw[:i]]
        draws=list(permutations(set(range(n))-set(raw),len(repeats)))
        for used in draws:
            out=list(raw)
            for i,s in zip(repeats,used):out[i]=s
            assert len(set(out))==a
            counter[tuple(out)]+=F(1,len(draws))
    assert len(counter)==120 and set(counter.values())=={F(n**a,120)}
    return n**a,len(counter)
print("iid words and equally weighted injections",replace())
def exponents():
    dc=0
    for D in list(range(3,101))+[200,500]:
        mu=F(1,10**5*(D+2)**2 * 2**(D+2))
        z=F(1,100*(D+2)); beta=z/10
        assert 1-2*beta-2*mu-4*mu*D > 1+mu-z
        assert F(1,2)-mu > z*D+beta
        assert 1+2*mu-2*D*(z-2*mu)-4*mu > 0
        assert z > 2*mu*(D+2)
        assert 1>2*mu*(D+1)
        dc+=1
    return dc
print("exponent samples",exponents())
def thin(L):
    checklatin(L);n=len(L);S=(0,1,2,3); k=len(S);m=F(n,k)
    counter=0
    for _ in range(72):
        T=tuple(sorted(rng.sample(range(n),rng.randrange(1,n+1))))
        x=rng.choice(T)
        h=rng.randrange(1,k+2)
        I=tuple(sorted(rng.sample(S,rng.randrange(h))))
        classes={a:rng.randrange(3) for a in T}
        S0=tuple(s for s in S if s not in I); T0=tuple(a for a in T if a!=x)
        part=[S0,T0]
        for den in [2,3]:
            # P(R)=1/den; seed probability 1/2, tau=(den-1)/(2den).
            # Condition on I subset R and x outside the seed.
            tau=F(den-1,2*den)
            denom=den**len(S0)*2**len(T0)
            bas=[Counter() for y in range(n)]; outer=Counter()
            for B in subs(S0):
                for U in subs(T0):
                    cnt=[[0]*3 for y in range(n)]
                    w=(den-1)**len(B)
                    for s in B:
                        for a in U:cnt[L[s][a]][classes[a]]+=1
                    for y in range(n):bas[y][tuple(cnt[y])]+=w
                    for s in B:outer[tuple(cnt[L[s][x]])]+=w
            pred=Counter()
            for y in range(n):
                cnt=[0]*3
                for s in S0:
                    for a in T0:
                        if L[s][a]==y:cnt[classes[a]]+=1
                for e in product(*(range(u+1) for u in cnt)):
                    prob=prod(comb(u,j) for u,j in zip(cnt,e))*tau**sum(e)*(1-tau)**(sum(cnt)-sum(e))
                    assert bas[y][e]==denom*prob
                    if any(L[s][x]==y for s in S0):
                        pred[e]+=denom*prob*F(den-1,den)
                    counter+=1
                assert sum(bas[y].values())==denom
            assert pred==outer
    return counter
print("thinned coefficients",sum(thin(L) for L in [cyclic(5),loop,group]))

def split():
    # Five possible incidences at a single symbol, h=3; choose up to four.
    # Each column either always captured or has any prescribed >=3 owners.
    S=tuple(range(5)); h=3
    opts=[None]+[set(I) for I in subs(S) if len(I)>=h]
    rows=subs(S)
    tests=0
    for sizes in range(1,5):
        fact=[(sizes,sizes*(sizes-1)),]
        for A in product(opts,repeat=sizes):
            acc=[[0,0],[0,0],[0,0]]
            for R in rows:
                f=sum(s in R and (I is None or not I.issubset(R))
                      for s,I in enumerate(A))
                for den in (2,3,5):
                    j=(2,3,5).index(den)
                    v=(den-1)**(5-len(R))
                    acc[j][0]+=v*f;acc[j][1]+=v*f*(f-1)
            for j,den in enumerate((2,3,5)):
                for i,num in enumerate(fact[0],1):
                    scaled=acc[j][i-1]
                    assert (den**(5-i)-i*den**(5-h))*num<=scaled<=den**(5-i)*num
                    tests+=1
    return tests
print("split bounds",split())
