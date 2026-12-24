"""Exact tests for the Catalan transfer and matching-size comparison.
Python >=3.10, standard library, no random choices or floating point.
"""
from math import comb, factorial
from itertools import combinations
from functools import lru_cache

def bound(n,d):
    return 1+n*d//(2*(6*d-5))

def kernels():
    total=pairs=0
    for D in range(1,81):
        d=D+1
        p=[1]*d
        y=[1]+[0]*D
        gradient=None
        for l in range(1,101):
            q=[]
            for r in range(d):
                den=d-r
                value=d*D*p[D]-r*(r-1)*p[r-1]
                assert value%den==0
                q.append(value//den)
            new=[D*sum(y[i:])+(D-i+1)*y[i-1] if i else D*sum(y)
                 for i in range(d)]
            # new = D^l y^(l); verify the Newton transform without fractions.
            falling=factorial(D)
            for r in (0,D//3,D//2,D):
                assert q[r]*falling==sum(new[i]*comb(r,i)*(falling//comb(D,i))
                                        for i in range(min(l,r)+1))
            z=[(i+1)*comb(2*l-i,l)//(l+1) if i<=l else 0 for i in range(d)]
            for j in range(1,d):
                assert new[j-1]*z[j]>=new[j]*z[j-1]
                assert y[j-1]*new[j]>=new[j-1]*y[j]
            fresh=[q[i+1]-q[i] for i in range(D)]
            assert min(fresh)>0
            if l==1:assert fresh==[1]*D
            if l==2:assert fresh==[2*D+2*i for i in range(D)]
            if gradient is not None:
                for a,b in zip(gradient,fresh):
                    assert b<=4*D*a
                    pairs+=1
            total+=1
            p,y,gradient=q,new,fresh
    print('Kernel iterates:',total,'paired difference bounds:',pairs,flush=True)

def ceilings(n,d,K):
    # Compute all [z^k]B^(n/(2d)), scaled by (2d)^k k!, from
    # 2d B F' = n B' F. This does not use the deletion recurrence.
    B=[comb(d,j)**2*factorial(j) for j in range(d+1)]
    out=[1]
    for k in range(1,K+1):
        v=0
        s=1
        for j in range(1,min(d,k)+1):
            v+=s*((n+2*d)*j-2*d*k)*B[j]*out[k-j]
            s*=2*d*(k-j)
        out.append(v)
    return out

def tests(n,d,k):
    # Scale F_t by 2^(L-t) L! / t! to keep everything integral.
    F=list(range(d+1))
    D=d-1
    above=1
    count=0
    for t in range(k-1,0,-1):
        h=[]
        for r in range(d):
            assert (F[d]-F[r])%(d-r)==0
            h.append((F[d]-F[r])//(d-r))
        if t==k-1:assert h==[1]*d
        else:assert all(h[i]>h[i+1] for i in range(D))
        a=(n-2*t)*F[d]
        assert a>=4*D*(2*t)*above>0
        above=a
        F=[r*(a-2*t*(r-1)*h[r-1]) for r in range(d+1)]
        count+=D
    # n F_0(d) / (2^k k!) is the desired coefficient.
    return n*F[d]*d**k,count

def recurrences():
    cases=checks=odd=boundary=divisible=0
    for d in range(2,65):
        ns=set(range(d+1,d+21))|{2*d*q for q in (1,2,3,5,8)}
        # Include the first integer n permitting each marked k, and both
        # adjacent integers (analytic identities also tested for odd nd).
        for k in (3,4,5,9,15,35,60):
            n0=-(-2*(6*d-5)*(k-1)//d)
            ns.update(n for n in (n0-1,n0,n0+1) if n>d)
        for n in sorted(ns):
            K=bound(n,d)
            f=ceilings(n,d,K)
            ks=sorted({1,2,3,4,5,K//2,K-1,K})
            for k in ks:
                if not 1<=k<=K:continue
                v,c=tests(n,d,k)
                assert v==f[k],(n,d,k,v,f[k])
                checks+=c
                cases+=1
                odd+=n%2
                boundary+=int(k==K)
                divisible+=int(n%(2*d)==0)
    print('Recurrence targets:',cases,'degree differences:',checks,
          'odd n:',odd,'last admissible k:',boundary,'2d divides n:',divisible,
          flush=True)

def regular_graphs(n,d):
    a=[0]*n
    def visit(i):
        if i==n:
            yield tuple(a)
            return
        candidates=[j for j in range(i+1,n) if a[j].bit_count()<d]
        for js in combinations(candidates,d-a[i].bit_count()):
            for j in js:
                a[i]|=1<<j
                a[j]|=1<<i
            if all(d-a[j].bit_count()<=n-i-2 for j in range(i+1,n)):
                yield from visit(i+1)
            for j in js:
                a[i]^=1<<j
                a[j]^=1<<i
    yield from visit(0)

def enumerate_component(a,d):
    n=len(a)
    assert all(x.bit_count()==d for x in a)
    m=[0]*(n//2+1)
    data=[[0]*(d+1) for _ in m]
    all_nodes=(1<<n)-1
    @lru_cache(None)
    def perfect(S):
        if S==0:return 1
        i=S&-S
        Q=S^i
        options=Q&a[i.bit_length()-1]
        count=0
        while options:
            j=options&-options
            options-=j
            count+=perfect(Q^j)
        return count
    for S in range(1<<n):
        if S.bit_count()%2:continue
        count=perfect(S)
        if not count:continue
        t=S.bit_count()//2
        m[t]+=count
        free=all_nodes^S
        for j,x in enumerate(a):
            if free>>j&1:
                data[t][(x&free).bit_count()]+=count
    triangle=any(a[i]&a[j] for i in range(n) for j in range(i) if a[i]>>j&1)
    blocks=all((a[i]&a[j]).bit_count() in (0,d) for i in range(n) for j in range(i))
    return n,m,data,triangle,blocks

def product(A,B,d):
    n,m,x,tri,full=A
    N,M,X,Tri,Full=B
    counts=[0]*((n+N)//2+1)
    y=[[0]*(d+1) for _ in counts]
    for i,u in enumerate(m):
        for j,v in enumerate(M):
            counts[i+j]+=u*v
            for r in range(d+1):
                y[i+j][r]+=x[i][r]*v+u*X[j][r]
    return n+N,counts,y,tri or Tri,full and Full

@lru_cache(None)
def target(n,d):
    f=ceilings(n,d,bound(n,d))
    return [(v,(2*d)**k*factorial(k)) for k,v in enumerate(f)]

def verify(A,d):
    n,m,data,tri,full=A
    comparisons=0
    for t in range(1,len(m)):
        assert sum(data[t])==(n-2*t)*m[t]
        assert sum(r*v for r,v in enumerate(data[t-1]))==2*t*m[t]
        # Prefix indicators and constants generate the monotone-test cone.
        loss=0
        for i in range(d):
            loss+=(d-i)*data[t][i]-i*(i+1)*data[t-1][i+1]
            assert loss>=0 and (not full or loss==0)
            comparisons+=1
        assert loss==0
    for k,(v,scale) in enumerate(target(n,d)):
        assert m[k]*scale<=v
        assert (m[k]*scale==v)==(k<=2 or (k==3 and not tri) or full)
    return comparisons

def graphs():
    graphs_checked=prefixes=structured=0
    for n in range(3,9):
        for d in range(2,n):
            if n*d%2:continue
            for a in regular_graphs(n,d):
                prefixes+=verify(enumerate_component(a,d),d)
                graphs_checked+=1
    # Products allow exact comparisons at higher k without enumerating
    # exponentially many vertex subsets across unrelated components.
    for d in range(2,7):
        complete=enumerate_component(tuple(((1<<(d+1))-1)^(1<<i)
                                          for i in range(d+1)),d)
        block=enumerate_component(tuple((1<<d)-1 if i>=d else ((1<<d)-1)<<d
                                       for i in range(2*d)),d)
        p=d+1
        crown=enumerate_component(tuple((((1<<p)-1)^(1<<(i%p)))<<(0 if i>=p else p)
                                        for i in range(2*p)),d)
        for seed in (complete,crown,block):
            for step in (seed,block):
                A=seed
                for copies in range(1,22):
                    prefixes+=verify(A,d)
                    structured+=1
                    A=product(A,step,d)
    print('All labeled d>=2 regular graphs n<=8:',graphs_checked,
          'additional products:',structured,'local-test prefixes:',prefixes)

if __name__=='__main__':
    kernels()
    recurrences()
    graphs()
