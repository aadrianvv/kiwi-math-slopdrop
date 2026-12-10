from collections import Counter
import random
from verify_speyer_free_separator_transfer import profiles_g,sort,mask


def rank(vs):
    basis={}
    for v in vs:
        while v:
            a=v.bit_length()
            if a in basis: v^=basis[a]
            else: basis[a]=v;break
    return len(basis)


def flats(vs):
    n=len(vs); E=(1<<n)-1
    R=[rank([v for i,v in enumerate(vs) if F>>i&1]) for F in range(1<<n)]
    rr=R[E]
    connected=all(R[F]+R[E^F]>rr for F in range(1,E))
    ff=[]
    for F in range(1,E):
        k=R[F]
        if all(R[F^(1<<i)]!=k if not F>>i&1 else R[F^(1<<i)]==k for i in range(n)):
            ff.append((F,k))
    return rr,connected,sort(ff)


def add(*polys):
    c=Counter()
    for poly in polys:
        for i,b in poly: c[i]+=b
    return tuple(sorted((i,b) for i,b in c.items() if b))


def compare(r,n,fs):
    # N on n points; free extension on n+1 points, phantom on n-1 points.
    tf=tuple((F,k) for F,k in fs if k<r-1)
    g=profiles_g(r-1,n-1,tf)
    assert profiles_g(r,n+1,fs)==add(profiles_g(r,n,fs),profiles_g(r-1,n,tf),((i+1,b) for i,b in g))
    return g


if __name__=="__main__":
    rng=random.Random(44)
    checked=0; found=None
    for target_r,n in [(3,6),(3,7),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10)]:
        for _ in range(500):
            vs=rng.choices(range(1,2**target_r),k=n)
            rr,connected,ff=flats(vs)
            if rr!=target_r or not connected: continue
            g=compare(rr,n,ff)
            checked+=1
            if min(dict(g).values(),default=0)<0:
                found=(vs,rr,g); break
        if found: break
    print("checked",checked,"connected cases; first negative",found)
    for r in range(2,7):
        n=2*r
        # Cyclic flats in a direct sum of parallel pairs are unions of pairs.
        ff=sort((sum(3<<(2*j) for j in range(r) if S>>j&1),S.bit_count()) for S in range(1,(1<<r)-1))
        assert compare(r,n,ff)==((r-1,(-1)**r),)
    print("verified exact alternating family for ranks 2 through 6")
