from fractions import Fraction
from itertools import permutations
from random import Random


def exceptions():
    # r(p^e) = phi(p^e)/max_roots(p^e).
    primes=[p for p in range(3,38,2) if all(p%d for d in range(2,int(p**.5)+1))]
    def rec(i,m,r):
        if i==len(primes):
            yield m
            return
        p=primes[i]
        yield from rec(i+1,m,r)
        e=1
        while True:
            f=Fraction(p**(e-1)*(p-1),(2 if e%2 else 1)*p**(e//2))
            if r*f>18: break
            yield from rec(i+1,m*p**e,r*f)
            e+=1
    return sorted(set(rec(0,1,Fraction(1))))

def witness(m):
    n=(m-1)//2
    a=[k*k%m for k in range(1,n+1)]
    center=sum(x*x for x in a)%m
    seen={center:()}
    rng=Random(m+316699)
    for t in range(240000):
        if len(seen)==m:break
        cap=min(3,n//2)
        r=min(cap,max(1,t%5))
        L=rng.sample(range(n),2*r)
        value=(center-sum((a[L[j]]-a[L[j+1]])**2 for j in range(0,len(L),2)))%m
        seen.setdefault(value,L)
    extra={}
    if len(seen)<m:
        assert n<=9, (m,sorted(set(range(m))-set(seen)))
        for pi in permutations(range(n)):
            val=sum(a[i]*a[pi[i]] for i in range(n))%m
            if val not in seen:extra.setdefault(val,pi)
            if len(seen)+len(extra)==m:break
    assert len(seen)+len(extra)==m
    for val,pi in extra.items():
        assert sorted(pi)==list(range(n)) and sum(a[i]*a[pi[i]] for i in range(n))%m==val
    if extra: print("non-involution exceptions",m,{val:tuple(i+1 for i in pi) for val,pi in extra.items()})
    for val,L in seen.items():
        perm=list(range(n))
        for j in range(0,len(L),2):
            u,v=L[j:j+2]
            perm[u],perm[v]=perm[v],perm[u]
        assert len(set(L))==len(L)
        assert sum(a[i]*a[perm[i]] for i in range(n))%m==val
    return len(seen)+len(extra)
if __name__=="__main__":
    E=exceptions()
    assert len(E)==78 and max(E)==1323
    counted=sum(witness(m) for m in E if m>=11)
    assert counted==sum(m for m in E if m>=11)
    print(f"{len(E)-5} exceptional odd moduli from 11 through {max(E)}; {counted} verified cyclic-ring permutation witnesses.")
    for p in (3,5,7):
        a=sorted({x*x%p for x in range(1,p)})
        z={sum(x*y for x,y in zip(a,b))%p for b in permutations(a)}
        assert len(z)<p
        print("Small field",p,sorted(z))
    # GF(9) represented in F_3[x]/(x^2+1).
    def plus(u,v):return ((u%3+v%3)%3)+3*((u//3+v//3)%3)
    def mul(u,v):return ((u%3)*(v%3)-(u//3)*(v//3))%3+3*(((u%3)*(v//3)+(u//3)*(v%3))%3)
    a=sorted({mul(x,x) for x in range(1,9)})
    from functools import reduce
    z={reduce(plus,(mul(x,y) for x,y in zip(a,b)),0) for b in permutations(a)}
    assert len(z)==5
    print("GF(9) has exactly",len(z),"attainable sums")
