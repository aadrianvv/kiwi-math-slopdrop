import random
from collections import defaultdict
from functools import lru_cache
from search_speyer_single_free_diagonal import rank as binary_rank
from verify_speyer_free_separator_transfer import sort
from verify_speyer_omega_boundary import one

def bits(A):
    while A:
        a=A&-A
        A-=a
        yield a

def subs(A):
    X=A
    while X:
        yield X
        X=(X-1)&A

def basis(E,R):
    B=0
    for v in bits(E):
        if R(B|v)>R(B): B|=v
    return B

def components(E,R):
    B=basis(E,R); r=R(E)
    rows={e:e for e in bits(E)}
    def root(e):
        while rows[e]!=e:
            e=rows[e]
        return e
    for e in bits(E^B):
        for b in bits(B):
            if R((B^b)|e)==r:
                rows[root(b)]=root(e)
    DD=defaultdict(int)
    for e in bits(E): DD[root(e)]|=e
    return tuple(DD.values())

def cyc(E,R):
    return sort((A,R(A)) for A in subs(E) if A!=E and all(R(A^e)==R(A) for e in bits(A)) and all(R(A|e)>R(A) for e in bits(E^A)))

def check(R,n):
    E=(1<<n)-1;r=R[E];u=n-2*r
    if u<1 or r<2:return None
    if any(R[A]+R[E^A]==r for A in range(1,E)):return None
    q=max(A.bit_count()-2*R[A] for A in range(1,E) if R[A]<r)
    qq=max((A.bit_count()-2*R[A] for A in range(1,E) if R[A]<r-1),default=-1)
    if u-q<=0 or qq>=u-q or 2*u<=3*q+1:return None
    D=defaultdict(list); debt=0; total=0
    @lru_cache(None)
    def omega(F,C):
        return one(R[F|C]-R[F],C.bit_count(),cyc(C,lambda A:R[F|A]-R[F]),R[F|C]-R[F])
    @lru_cache(None)
    def reserve(F):
        return one(R[F],F.bit_count()+1,cyc(F,lambda A:R[A]),R[F])
    I=basis(E,lambda A:R[A])
    for F in subs(E):
        if F==E or F.bit_count()<2*R[F]-1 or any(R[F|e]==R[F] for e in bits(E^F)):continue
        X=E^F
        cc=components(X,lambda A:R[F|A]-R[F])
        t=reserve(F)
        if not t:continue
        for C in cc:t*=omega(F,C)
        if not t:continue
        total+=(-1)**(len(cc)-1)*t*(R[F]-(I&F).bit_count())
        if len(cc)%2==0:
            debt+=1
            assert len(cc)==2
            assert all((C.bit_count()-2*(R[F|C]-R[F]))>max(qq,1-2*R[F]+F.bit_count()) for C in cc)
            for C in cc:D[F|C].append(reserve(F)*omega(F,C))
    pol=one(r,n,cyc(E,lambda A:R[A]),r-1)
    assert total==pol and total>=0,(r,n,total,pol,D)
    assert all(sum(vals)<=reserve(H) for H,vals in D.items())
    shared=sorted((len(vals),sum(vals),reserve(H)) for H,vals in D.items() if len(vals)>1)
    return r,n,q,debt,shared,total

def gf_rank(vs,p):
    if not vs:return 0
    piv={}
    for vv in vs:
        v=list(vv)
        for j in range(len(v)):
            if not v[j]:continue
            if j in piv:
                a=v[j]
                v=[(u-a*w)%p for u,w in zip(v,piv[j])]
            else:
                d=pow(v[j],-1,p)
                piv[j]=[(d*u)%p for u in v]
                break
    return len(piv)

if __name__=='__main__':
    rng=random.Random(384)
    k=d=multi=0
    for r in range(3,7):
        for u in range(1,5):
            n=2*r+u
            for j in range(35):
                if n>=2**r:continue
                V=rng.sample(range(1,2**r),n)
                R=[binary_rank([V[i.bit_length()-1] for i in bits(A)]) for A in range(1<<n)]
                t=check(R,n)
                if t is not None:
                    k+=1;d+=t[3];multi+=len(t[4])
    print('random',k,d,multi,flush=True)
    for q,p in [(0,3),(1,5),(2,5),(3,7)]:
        V=[(1,0,0)]
        V += [(x,1,0) for x in range(q+3)]
        V += [(x,0,1) for x in range(q+3)]
        n=len(V);R=[gf_rank([V[i.bit_length()-1] for i in bits(A)],p) for A in range(1<<n)]
        print('two lines critical',check(R,n),flush=True)
    p=5
    V=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(1,p-1,0,0),(1,0,p-1,0),(0,1,p-1,0)]
    V += [(x,0,0,1) for x in range(3)]
    n=len(V);R=[gf_rank([V[i.bit_length()-1] for i in bits(A)],p) for A in range(1<<n)]
    print('shared receiver',check(R,n),flush=True)

    for q,u,a,p in [(2,4,2,7),(5,9,2,11)]:
        V=[(1,0,0)]*a
        e1=u-q; e2=u+2-a-e1
        V += [(x,1,0) for x in range(2+e1)]
        V += [(x,0,1) for x in range(2+e2)]
        n=len(V);R=[gf_rank([V[i.bit_length()-1] for i in bits(A)],p) for A in range(1<<n)]
        print('beyond half-imbalance',check(R,n),flush=True)
    p=7
    V=[(1,0,0,0)]+[(x,1,0,0) for x in range(3)]
    V += [(x,0,1,0) for x in range(4)]
    V += [(x,0,0,1) for x in range(4)]
    n=len(V);R=[gf_rank([V[i.bit_length()-1] for i in bits(A)],p) for A in range(1<<n)]
    print('nontrivial whole sender',check(R,n),flush=True)
