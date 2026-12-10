"""Standard-library implementation of the signed quotient recursion."""
from functools import lru_cache
from collections import Counter
from itertools import product,combinations
from fractions import Fraction
from math import factorial

def lambdas(n, top=None):
    if n==0:
        yield ()
        return
    for a in range(min(n,n if top is None else top),0,-1):
        for rest in lambdas(n-a,a): yield (a,)+rest

def signed_type(s,d):
    seen=set(); ans=[]
    for i in range(len(s)):
        if i in seen:continue
        j=i; k=0;p=1
        while j not in seen:
            seen.add(j);k+=1;p*=d[j];j=s[j]
        ans.append((k,p))
    return tuple(sorted(ans))

def representative(t):
    s=[];d=[]
    for k,p in t:
        j=len(s)
        s+=list(range(j+1,j+k))+[j]
        d+=[1]*(k-1)+[p]
    return tuple(s),tuple(d)

def orbits(s,d):
    unseen=set(combinations(range(len(s)),2)); out=[]
    while unseen:
        u,v=min(unseen); t=(u,v);p=1
        r=[]
        while (u,v) in unseen:
            unseen.remove((u,v))
            r.append((u,v,p))
            p*=d[u]*d[v]
            u,v=sorted((s[u],s[v]))
        assert (u,v)==t
        if p==-1:return None
        out.append(r)
    return out

@lru_cache(maxsize=None)
def partitions(n):
    if not n:return ((),)
    out=[]
    for p in partitions(n-1):
        out.append(p+((n-1,),))
        for j in range(len(p)):
            out.append(p[:j]+(p[j]+(n-1,),)+p[j+1:])
    return tuple(out)

@lru_cache(maxsize=None)
def invariant_partitions(s):
    out=[]
    for p in partitions(len(s)):
        block={i:j for j,b in enumerate(p) for i in b}
        q=tuple(block[s[b[0]]] for b in p)
        if all(block[s[i]]==q[j] for j,b in enumerate(p) for i in b):
            out.append((p,q))
    return tuple(out)

@lru_cache(maxsize=None)
def reduced(t):
    s,d=representative(t)
    O=orbits(s,d)
    if O is None:return 0
    ans=2**len(O);n=len(s)
    for p,q in invariant_partitions(s):
        if len(p)==n:continue
        free=[i for b in p for i in b[1:]]
        mult=Counter()
        for signs in product((1,-1),repeat=len(free)):
            U=[1]*n
            for i,b in zip(free,signs):U[i]=b
            v=tuple(d[b[0]]*U[s[b[0]]] for b in p)
            if all(d[i]*U[i]*U[s[i]]==v[j] for j,b in enumerate(p) for i in b):
                mult[signed_type(q,v)]+=1
        ans-=sum(c*reduced(a) for a,c in mult.items())
    assert ans>=0,(t,ans)
    return ans

def count_fixed(s):
    return sum(reduced(signed_type(q,(1,)*len(q))) for _,q in invariant_partitions(s))

def count_unlabeled(n):
    ans=Fraction(0)
    for t in lambdas(n):
        s,_=representative(tuple((k,1) for k in t))
        z=1
        for k,r in Counter(t).items():z*=k**r*factorial(r)
        ans+=Fraction(count_fixed(s),z)
    assert ans.denominator==1
    return int(ans)

def brute(s,d):
    Os=orbits(s,d)
    if Os is None:return 0,0
    n=len(s);mask=(1<<n)-1;R=C=0
    for signs in product((1,-1),repeat=len(Os)):
        rows=[0]*n
        for O,z in zip(Os,signs):
            for i,j,p in O:
                if p*z==-1:
                    rows[i]|=1<<j
                    rows[j]|=1<<i
        V=set(rows)
        no_opposite=all((x^mask) not in V for x in V)
        R+=no_opposite and len(V)==n
        C+=no_opposite
    return R,C

if __name__=="__main__":
    from argparse import ArgumentParser
    ap=ArgumentParser()
    ap.add_argument("--max",type=int,default=10)
    ap.add_argument("--brute",type=int,default=6)
    a=ap.parse_args()
    checks=0
    for n in range(a.max+1):
        ans=count_unlabeled(n)
        if n<=a.brute:
            for t in lambdas(n):
                for ds in product((1,-1),repeat=len(t)):
                    k=signed_type(*representative(tuple(zip(t,ds))))
                    s,d=representative(k)
                    r,c=brute(s,d)
                    assert r==reduced(k),(k,r,reduced(k))
                    if all(z==1 for z in d):assert c==count_fixed(s),(s,c,count_fixed(s))
                    checks+=1
        print(n,ans,flush=True)
    print(checks,"signed brute-force controls passed")
