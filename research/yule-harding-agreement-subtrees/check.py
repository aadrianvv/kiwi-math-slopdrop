#!/usr/bin/env python3
"""Rational bounds and independent small tree checks for PROOF.md."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations


def enclose_power(x, a, b, scale=10**8):
    # Positive x<=1, a,b positive integers.  All comparisons use integers.
    num = x.numerator**a * scale**b
    den = x.denominator**a
    lo, hi = 0, scale+1
    while lo+1 < hi:
        m = (lo+hi)//2
        if m**b*den <= num:
            lo = m
        else:
            hi = m
    assert lo**b*den <= num < hi**b*den
    return Q(lo,scale), Q(hi,scale)


def constants():
    h = Q(1477,1000)
    A, B, D = [enclose_power(x,h.numerator,h.denominator)
               for x in [Q(15,16),Q(1,2),Q(1,16)]]
    a = 2*(A[0]-B[1])/h
    q = 2*(B[0]-D[1])/h
    z = 2*(1-A[1])/h
    assert a > 0 and q > 0 and 0 < z <= 2*(1-A[0])/h < 1
    gain = (a*a+q*q)/(1-z)**2
    assert gain > Q(10001,10000)
    print('Lower policy gain strictly above', gain)
    b = Q(247,500)
    r,p = 2*b,80
    assert p*(1-r)==Q(24,25)
    assert Q(195,100)**25>2**24
    pi_upper = Q(22,7)
    assert Q(283,1000)**2>2*pi_upper/(p*r)
    kernel = 4/(1+p*b)+Q(195,100)*pi_upper/2*Q(283,1000)
    assert kernel < Q(97,100)
    print('Upper kernel strictly below',kernel)
    p0 = 200
    w = 4/Q(1+p0//25)+4/Q(1+p0//25)**2
    assert w < Q(1,2)
    assert Q(1,2)+Q(8,201)+Q(1,2**210)<1
    assert 8*9*Q(4)**(-8)==Q(72,65536)
    assert 101*9**2*2**213<2**227


def tree(fractions):
    # A finite prefix-complete tree. Its node masses are exact rationals.
    mass={'':Q(1)}
    for address,x in sorted(fractions.items()):
        mass[address+'0']=mass[address]*x
        mass[address+'1']=mass[address]*(1-x)
    return mass


def antichains(mass,v=''):
    yield (v,)
    if v+'0' in mass:
        yield from antichains(mass,v+'0')
        yield from antichains(mass,v+'1')
        for a in antichains(mass,v+'0'):
            for b in antichains(mass,v+'1'):
                yield a+b


def shape(vertices):
    # Independent labeled restriction: cluster sets, unary steps ignored.
    clusters = set()
    for v in vertices:
        for i in range(len(v)+1):
            clusters.add(tuple(j for j,w in enumerate(vertices)
                               if w.startswith(v[:i])))
    return frozenset(clusters)


def enumerate_pairs(x,y):
    # Directly enumerate compatible antichain pairings.
    left=list(antichains(x))
    right=list(antichains(y))
    pairs=[]
    for a in left:
        for b in right:
            if len(a)!=len(b):
                continue
            for z in permutations(b):
                if shape(a)==shape(z):
                    pairs.append((len(a),min(x[i] for i in a),
                                  min(y[i] for i in z),
                                  min(x[i]*y[j] for i,j in zip(a,z))))
    return pairs


def recursive(x,y,cutx,cuty,cutprod):
    @lru_cache(None)
    def opt(v,w):
        if (x[v]<cutx or y[w]<cuty or x[v]*y[w]<cutprod):
            return 0
        possibilities=[1]
        if v+'0' in x:
            possibilities.extend(opt(v+i,w) for i in '01')
        if w+'0' in y:
            possibilities.extend(opt(v,w+i) for i in '01')
        if v+'0' in x and w+'0' in y:
            possibilities.extend(opt(v+'0',w+i)+opt(v+'1',w+j)
                                 for i,j in ['01','10'])
        return max(possibilities)
    return opt('','')


def finite_replay():
    grids=[
        {'':Q(1,2),'0':Q(1,2),'1':Q(1,2)},
        {'':Q(2,7),'0':Q(1,3),'1':Q(1,5)},
        {'':Q(4,5),'0':Q(5,6),'00':Q(2,3)},
        {'':Q(1,3),'1':Q(7,8),'10':Q(6,7)},
    ]
    nchecks=0
    for p in grids:
        for q in grids:
            x,y=tree(p),tree(q)
            candidates=enumerate_pairs(x,y)
            thresholds=[(u,v,Q(0)) for u in set(x.values())
                        for v in set(y.values())]
            thresholds += [(Q(0),Q(0),w) for w in set(i*j
                            for i in x.values() for j in y.values())]
            for i,j,k in thresholds:
                expected=max(n for n,a,b,z in candidates
                             if a>=i and b>=j and z>=k)
                assert expected == recursive(x,y,i,j,k)
                nchecks+=1
    print('Exact finite pairing/recursion comparisons:',nchecks)


if __name__=='__main__':
    constants()
    finite_replay()

