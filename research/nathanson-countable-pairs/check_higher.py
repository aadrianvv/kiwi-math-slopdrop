#!/usr/bin/env python3
"""Independent finite tests for higher-orders.md. No infinite conclusion rests on them."""
from functools import reduce
from itertools import product, combinations, combinations_with_replacement
from math import gcd


def partitions_up_to(n, m=1):
    """All nondecreasing positive tuples of sum at most n, including the empty tuple."""
    yield ()
    for i in range(m, n+1):
        for rest in partitions_up_to(n-i, i):
            yield (i,)+rest


def test_patterns(bound=18):
    count=0
    for h in range(3,bound+1):
        parts=list(partitions_up_to(h))
        exceptions=set()
        for P,Q in product(parts,repeat=2):
            if len(P)+len(Q)>h:
                continue
            d=tuple(-i for i in reversed(Q))+(0,)*(h-len(P)-len(Q))+P
            count+=1
            g=reduce(gcd,(x-d[-1] for x in d),0)
            if g>h:
                exceptions.add(d)
            elif g==0:
                assert d==(d[0],)*h and abs(d[0])<=1
        assert exceptions=={(-h,)+(1,)*(h-1),(-1,)*(h-1)+(h,)}
    print("Pattern tests:",count,"differences up to permutation through order",bound)


def test_h3_diagonals(e):
    # For arbitrary fresh at order 3, independently enumerate all equalities on C_e^2.
    # A has exactly one old label 0; t may be an already represented target.
    G=list(product(range(e),repeat=2))
    zero=(0,0)
    def sm(tup):
        return tuple(sum(s)%e for s in zip(*tup))
    def mul(i,x):
        return tuple((i*a)%e for a in x)
    tests=0
    for fresh in combinations(G[1:],3):
        t=sm(fresh)
        sums={}
        for tup in combinations_with_replacement((zero,)+fresh,3):
            sums.setdefault(sm(tup),[]).append(tup)
        if any(len(sums[v])!=1 for v in set(sums)-{zero,t} if not
               any(mul(3,x)==v for x in fresh)):
            continue
        def matches_diag(i,tup):
            return tup==(fresh[i],)*3 or tup==(zero,)+fresh[:i]+fresh[i+1:]
        expected={mul(3,x):i for i,x in enumerate(fresh) if mul(4,x)==t}
        for v,i in expected.items():
            assert v in sums and len([tup for tup in sums[v] if matches_diag(i,tup)])==2
        tests+=1
    print("Diagonal equivalences on C_%d^2:"%e,tests)


def test_fourier():
    # Exhaust every subset of C4 x C2 and every cubic target. Check the exact
    # Fourier formula, the maximum bound, and the signed-coset error formula.
    G=list(product(range(4),range(2)))
    def chi(k,x):
        return (1j)**((k[0]*x[0]+2*k[1]*x[1])%4)
    for mask in range(256):
        F=[x for i,x in enumerate(G) if (mask>>i)&1]
        alpha=len(F)/8
        coeff={k:sum(chi(k,x).conjugate() for x in F)/8 for k in G}
        M=max(abs(coeff[k]) for k in G[1:])
        assert abs(sum(abs(coeff[k])**2 for k in G[1:])-alpha*(1-alpha))<1e-12
        for t in G:
            prob=sum(1 for x,y,z in product(F,repeat=3)
                     if (x[0]+y[0]+z[0])%4==t[0] and (x[1]+y[1]+z[1])%2==t[1])/64
            fourier=sum(coeff[k]**3*chi(k,t) for k in G)
            assert abs(fourier-prob)<1e-12
            assert abs(alpha**3-prob)<=M*alpha*(1-alpha)+1e-12
        for k in [(2,0),(0,1),(2,1)]:
            sign=1 if coeff[k].real>=0 else -1
            C={x for x in G if chi(k,x)==sign}
            assert len(C.symmetric_difference(F))/8==0.5-abs(coeff[k])
    print("Cubic Fourier identities:",256*8,"set-target pairs")


if __name__=="__main__":
    test_patterns()
    test_h3_diagonals(4)
    test_h3_diagonals(8)
    test_fourier()

