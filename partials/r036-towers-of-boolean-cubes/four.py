"""Exact norm certificate for the 3,4 tower bound. Python 3.10+, no dependencies."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb

def parents(x):
    for i, a in enumerate(x):
        if i+1 == len(x) or a > x[i+1]:
            yield x[:i] + ((a-1,) if a > 1 else ()) + x[i+1:]

def children(x):
    for i, a in enumerate(x+(0,)):
        if i == 0 or x[i-1] > a:
            yield x[:i] + (a+1,) + x[i+1:]

def layers(k):
    L = {1: {frozenset([()])}}
    for s in range(2, k+1):
        L[s] = {T | {y} for T in L[s-1] for x in T for y in children(x)
                if y not in T and all(v in T for v in parents(y))}
    return L

@lru_cache(None)
def bits(p):
    return sum(1 << (19-i+a) for i,a in enumerate(p+(0,)*(20-len(p))))

@lru_cache(None)
def data(U):
    p = len(U)
    width = max((x[0] if x else 0) for x in U)
    height = max(map(len, U))
    sign = (width > height) - (width < height)
    if p == 3:
        D = [Q(1028,1000), Q(98,100), Q(98,100)]
    else:
        z = Q(1)
        if p >= 4 and max(width,height) == p-1:
            z = {4:Q(105,100),5:Q(108,100)}.get(p,Q(11,10))
        if p >= 6 and max(width,height) == p-2:
            z = Q(102,100)
        D = [z]*p
    return tuple(bits(x) for x in sorted(U)), tuple(z**sign for z in D)

def transition(U,V):
    left,_ = data(U)
    right,_ = data(V)
    rows = [[j for j,b in enumerate(right) if a & ~(2*b+1) == 0] for a in left]
    if all(rows) and len(set().union(*rows)) == len(V):
        return rows

@lru_cache(None)
def lower(h,s):
    # Floor of the squared allowance times 10^8, divided back by 10^8.
    power = 6**(34*h) * Q(32,3)**(3*s-14*h)
    scale = 10**8
    target = power * scale**51
    lo,hi = 0,1
    while hi**51 <= target:
        hi *= 2
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**51 <= target:
            lo = m
        else:
            hi = m
    return Q(lo,scale)

def certify(rows,du,dv,bound):
    # Test positive definiteness of bound*I - M M^T, using the smaller side.
    if len(du) > len(dv):
        rows = [[i for i,R in enumerate(rows) if j in R] for j in range(len(dv))]
        du,dv = tuple(1/x for x in dv),tuple(1/x for x in du)
    rows = list(map(set,rows))
    n = len(du)
    a = [[(bound if i == j else 0) - du[i]*du[j]*sum(1/dv[t]**2 for t in R & S)
          for j,S in enumerate(rows)] for i,R in enumerate(rows)]
    for i in range(n):
        assert a[i][i] > 0
        for j in range(i+1,n):
            c = a[j][i]/a[i][i]
            for k in range(i+1,n):
                a[j][k] -= c*a[i][k]

def run():
    L = layers(17)
    assert Q(1149,1000)**17 < Q(32,3) < Q(1150,1000)**17
    assert 19*Q(11,10)**4 < lower(1,20)
    internal = ends = tight = 0
    for p in range(2,18):
        for q in range(2,20-p):
            for U in L[p]:
                for V in L[q]:
                    rows = transition(U,V)
                    if rows:
                        certify(rows,data(U)[1],data(V)[1],lower(1,p+q))
                        internal += 1
    # Ends. For p>=5 or q>=8 use a uniform bound, maximized at p=5 or q=8.
    for p in range(2,6):
        for q in range(2,9):
            b = lower(2,1+2*p+q)
            if p==5 or q==8:
                assert min(4*q,q+3*comb(p,2))*Q(11,10)**2 < b
                continue
            U = frozenset([()] + [(j,) for j in range(1,p)])
            for V in L[q]:
                rows = transition(U,V)
                if not rows:
                    continue
                counts = [sum(j in R for R in rows) for j in range(q)]
                val = sum((x/z)**2 for x,z in zip(counts,data(V)[1]))
                if val == b:
                    assert (p,q,b)==(4,6,24)
                    tight += 1
                else:
                    assert val < b, (p,q,V,val,b)
                ends += 1
    print('Internal pairs, end pairs, possible tight ends:',internal,ends,tight)

if __name__ == '__main__':
    run()
