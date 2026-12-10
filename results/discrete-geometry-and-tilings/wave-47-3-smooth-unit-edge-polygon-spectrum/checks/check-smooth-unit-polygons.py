"""Exact Hirzebruch-fan check and prescribed-length decision routine."""
from functools import cache
from math import comb, gcd

@cache
def wedge(n):
    if n == 0:
        return ((),)
    return tuple(
        tuple((u+v,v) for u,v in L) + ((1,1),) + tuple((u,u+v) for u,v in R)
        for i in range(n) for L in wedge(i) for R in wedge(n-1-i)
    )

def fans(s):
    for i in range(s+1):
        for j in range(s-i+1):
            for k in range(s-i-j+1):
                for I in wedge(i):
                    for J in wedge(j):
                        for K in wedge(k):
                            for L in wedge(s-i-j-k):
                                yield ([(1,0,0)] + [(u,v,0) for u,v in I]
                                       + [(0,1,0)] + [(-v,u,v) for u,v in J]
                                       + [(-1,0,1)] + [(-u,-v,u) for u,v in K]
                                       + [(0,-1,0)] + [(v,-u,0) for u,v in L])

def coefficients(fan, lens):
    return tuple(sum(d*v for d,v in zip(lens, axis)) for axis in zip(*fan))

def realize(lens):
    n=len(lens)
    if n==3:
        return [(1,0),(0,1),(-1,-1)] if len(set(lens))==1 else None
    for fan in fans(n-4):
        for i in range(n):
            x,y,z=coefficients(fan,lens[i:]+lens[:i])
            if not x and y%z==0:
                a=-y//z
                vectors=[(u,v+a*w) for u,v,w in fan]
                return vectors[-i:]+vectors[:-i] if i else vectors
    return None

def det(u,v):
    return u[0]*v[1]-u[1]*v[0]

def check(vectors, lengths):
    W=[(u*d,v*d) for (u,v),d in zip(vectors,lengths)]
    assert sum(x for x,y in W)==sum(y for x,y in W)==0
    P=[(0,0)]
    for x,y in W:
        u,v=P[-1]; P.append((u+x,v+y))
    n=len(W)
    for i,((x,y),d) in enumerate(zip(W,lengths)):
        assert gcd(abs(x),abs(y))==d
        assert det(vectors[i],vectors[(i+1)%n])==1
        a,b=P[i]
        assert all(det((x,y),(u-a,v-b))>0 for j,(u,v) in enumerate(P[:-1]) if j not in {i,(i+1)%n})

def paired_insert(vectors):
    V=list(vectors); C=set(zip(V,V[1:]+V[:1]))
    for (a,b),(c,d) in sorted(C):
        if ((-a,-b),(-c,-d)) not in C: continue
        return [r for u,v in zip(V,V[1:]+V[:1])
                for r in ([u,(u[0]+v[0],u[1]+v[1])]
                          if (u,v) in {((a,b),(c,d)),((-a,-b),(-c,-d))} else [u])]
    raise AssertionError("no opposite cone pair")

if __name__=="__main__":
    for n in (5,7,11,9,13):
        total=balanced=positive=0
        for fan in fans(n-4):
            total+=1
            X,Y,Z=coefficients(fan,[1]*n)
            if X==0:
                balanced+=1
                if Y%Z==0:
                    positive+=1
                    check([(x,y-Y//Z*z) for x,y,z in fan],[1]*n)
        assert total==4*comb(2*(n-4)+4,n-4)//(2*(n-4)+4)
        assert bool(positive)==(n in (9,13))
        print(f"k={n}, fan templates={total}, x-balanced={balanced}, closed={positive}")
    V=[(1,0),(0,1),(-1,4),(-1,3),(-2,5),(-1,2),(-1,1),(0,-1),
       (1,-5),(1,-4),(1,-3),(1,-2),(1,-1)]
    for seed in [[(1,0),(0,1),(-1,0),(0,-1)],V]:
        for _ in range(45):
            check(seed,[1]*len(seed))
            seed=paired_insert(seed)
    for lens in [[1,2,1,4], [3,3,3], [2,3,2,3], [6,5,4,3,2], [4,2,4,8]]:
        V=realize(lens)
        if V is not None: check(V,lens)
    print("90 paired-insertion constructions and weighted polygon geometry checks passed.")
