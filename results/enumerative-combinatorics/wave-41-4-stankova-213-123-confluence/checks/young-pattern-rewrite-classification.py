#!/usr/bin/env python3
"""All directed distinct length-3 pattern rules on Young transversals."""
from itertools import combinations, permutations
from functools import lru_cache

def shape_supports(f,p,t):
    return min(p[i] for i in t)>=f[t[-1]]

def standard(q):
    return tuple(sorted(q).index(x)+1 for x in q)

def move(p,t,tau):
    v=sorted(p[i] for i in t)
    q=list(p)
    for i,r in zip(t,tau):q[i]=v[r-1]
    return tuple(q)

def floorvec(p,ts):
    f=list(p)
    for t in ts:f[t[-1]]=min(f[t[-1]],*(p[i] for i in t))
    for k in range(len(f)-2,-1,-1): f[k]=min(f[k],f[k+1])
    return tuple(f)

sigmas=list(permutations((1,2,3)))
def dig(s):return ''.join(map(str,s))

for sigma in sigmas:
    for tau in sigmas:
        if sigma==tau:continue
        fail=None
        for n in range(4,7):
            triples=list(combinations(range(n),3))
            forks=[(s,t) for s,t in combinations(triples,2) if len(set(s+t))==n]
            for p in permutations(range(1,n+1)):
                for s,t in forks:
                    if any(standard([p[i] for i in u])!=sigma for u in (s,t)):continue
                    f=floorvec(p,(s,t))
                    @lru_cache(None)
                    def term(q):
                        c=[move(q,u,tau) for u in triples if shape_supports(f,q,u) and standard([q[i] for i in u])==sigma]
                        assert all((r<q)==(tau<sigma) for r in c)
                        return frozenset().union(*(term(r) for r in c)) if c else frozenset([q])
                    q,r=move(p,s,tau),move(p,t,tau)
                    Q,R=term(q),term(r)
                    if not Q&R:
                        fail=(n,f,dig(p),dig(q),dig(r),','.join(sorted(map(dig,Q))),','.join(sorted(map(dig,R))))
                        break
                if fail:break
            if fail:break
        print(dig(sigma),dig(tau),'confluent' if fail is None else 'counterexample',*(fail or ()))
