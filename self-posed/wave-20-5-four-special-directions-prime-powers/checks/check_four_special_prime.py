#!/usr/bin/env python3
"""Exhaust normalized four-direction quadratic profiles below the analytic cutoff."""
from collections import defaultdict, Counter
from itertools import product
from math import isqrt
from fractions import Fraction

def isprime(p):
    return p>=2 and not any(p%d==0 for d in range(2,isqrt(p)+1))

def search(p):
    ns=next(x for x in range(1,p) if pow(x,(p-1)//2,p)==p-1)
    profiles={}
    for t in (1,ns):
        P=defaultdict(dict)
        for c in range(p):
            vals=[(t*x*x+c)%p for x in range(p)]
            m,r=divmod(sum(vals),p)
            assert r==0
            P[m][c]=sum((x-m)**2 for x in vals)
        profiles[t]=P
    def tab(a):
        return profiles[1 if pow(a%p,(p-1)//2,p)==1 else ns]
    stats=Counter()
    for lam in range(2,p):
        for t in (1,ns):
            A=((lam-1)*t,lam*(1-lam)*t,-lam*t,t)
            P=[tab(a) for a in A]
            for m in set.intersection(*(set(tab0) for tab0 in P)):
                if not 0<m<p:continue
                V=[p0[m] for p0 in P]
                if sum(min(v.values()) for v in V)>p*m*(p-m):continue
                for c0,c1,c2 in product(*[list(v) for v in V[:3]]):
                    c3=(3*m-c0-c1-c2)%p
                    if c3 not in V[3]:continue
                    stats['constant+mean']+=1
                    cs=(c0,c1,c2,c3)
                    if sum(v[c] for v,c in zip(V,cs))!=p*m*(p-m):continue
                    stats['variance']+=1
                    dd=[[(a*x*x+c)%p for x in range(p)] for a,c in zip(A,cs)]
                    if all(dd[0][x]+dd[1][y]+dd[2][(x+y)%p]+dd[3][(x+lam*y)%p] in (3*m,3*m+p)
                           for x,y in product(range(p),repeat=2)):
                        stats['valid']+=1
                        if p>=17:print('WITNESS',p,lam,t,m,cs,flush=True)
    return stats

for p in range(5,67,2):
    if isprime(p):
        s=search(p)
        print(p,dict(s),flush=True)
        if p in (5,7,11,13,17):assert s['valid']>0
        else:assert not s['valid']
print('PASS: all prime exceptions to the analytic cutoff screened; largest witnessed exceptional prime 17')

for p,expected in [(11,Fraction(6,121)),(13,Fraction(8,169))]:
    nu=next(a for a in range(1,p) if pow(a,(p-1)//2,p)==p-1)
    minima=[]
    for a,c in product([1,nu],range(p)):
        seq=[(a*t*t+c)%p for t in range(p)]
        minima.append(Fraction(p*sum(v*v for v in seq)-sum(seq)**2,p**4))
    assert min(minima)==expected
    assert 2*expected+Fraction(p*p-1,6*p*p)>Fraction(1,4)
print('PASS: the two small-characteristic variance improvements are exact')

p=7
ns=next(a for a in range(1,p) if pow(a,(p-1)//2,p)==p-1)
def scaled_variance(seq,p):
    return Fraction(len(seq)*sum(t*t for t in seq)-sum(seq)**2,len(seq)**2*p*p)
exact=min(scaled_variance([(x*x+a*y*y+c)%p for x,y in product(range(p),repeat=2)],p)
          for a,c in product([1,ns],range(p)))
assert exact==Fraction(152,2401)>Fraction(1,16)
print('PASS: rank-two variance at characteristic 7')
