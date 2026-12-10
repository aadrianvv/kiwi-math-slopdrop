"""Exact weighted count of bipartite graphical degree tuples; brute checks."""
from collections import defaultdict, Counter
from itertools import product
from math import comb
from random import Random

def bip(p,q,L,R):
    assert len(L)>=q+1 and len(R)>=p+1
    # a_1,...,a_p are sorted left degrees; b_i is right survival at i.
    D={(q+1, 0, b, 0):comb(q,b)*R[0]**(q-b) for b in range(q+1)}
    for i in range(1,p+1):
        Z=defaultdict(int)
        for (v,r,b,s),coef in D.items():
            free=p-i+1+r
            for a in range(min(q,v,b+s)+1):
                f=coef
                if a!=v and r:f*=comb(free,r)*L[v]**r
                rr=r+1 if a==v else 1
                ns=s+b-a
                if i==p:
                    if ns==0:Z[-1,-1,-1,-1]+=f*L[a]**rr*R[p]**b
                else:
                    for bb in range(b+1):
                        Z[a,rr,bb,ns]+=f*comb(b,bb)*R[i]**(b-bb)
        D=Z
    return D.get((-1,-1,-1,-1),0)

def literal(p,q,L,R):
    counts=Counter()
    for M in product((0,1), repeat=p*q):
        a=tuple(sum(M[i*q:(i+1)*q]) for i in range(p))
        b=tuple(sum(M[i*q+j] for i in range(p)) for j in range(q))
        counts[a,b]=1
    out=0
    for A,B in counts:
        prod=1
        for a in A:prod*=L[a]
        for b in B:prod*=R[b]
        out+=prod
    return out

if __name__=='__main__':
    rng=Random(830376); tests=0
    for p,q in product(range(1,5),repeat=2):
        for _ in range(3):
            L=[rng.randrange(4) for _ in range(q+1)]
            R=[rng.randrange(4) for _ in range(p+1)]
            assert bip(p,q,L,R)==literal(p,q,L,R)
            tests+=1
    print(tests,'independent weighted checks against binary-matrix enumeration')
