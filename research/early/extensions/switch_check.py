"""Exact arithmetic checks for switch.md."""
from fractions import Fraction
from functools import cache
from math import comb

def exact(r, N, m):
    ell = m - (r-1)*N
    d, b = divmod(m, r)
    return (Fraction(N+1+(r-1)*(ell+1), r*(ell+1)*comb(N+r,r)),
            Fraction((b+1)*d+r+1, comb(d+r,r)*(b+1)*(d+r+1)))

@cache
def nested(ds, seen=0, maximum=0):
    if not ds:
        return Fraction(1)
    return sum(nested(ds[:i]+ds[i+1:], seen+1, max(maximum,x)) /
               (seen+1+max(maximum,x)) for i,x in enumerate(ds))

def sign(r,N,ell):
    a,b = exact(r,N,(r-1)*N+ell)
    return (a>b)-(a<b)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions for this check.")
    trials = 0
    for r in range(2,8):
        for N in [9,20,49,100]:
            for ell in range(1,N):
                m = (r-1)*N+ell
                a,bval = exact(r,N,m)
                d,b = divmod(m,r)
                assert a == nested((N,)*(r-1)+(ell,))
                assert bval == nested((d+1,)*b+(d,)*(r-b))
                a1,b1 = exact(r,N,m+1)
                assert 1-a1/a == Fraction(N+1,(ell+2)*(N+1+(r-1)*(ell+1)))
                assert 1-b1/bval == Fraction(r+1,(b+2)*((b+1)*d+r+1))
                trials += 1
    print('Exact formula checks',trials)
    checks = 0
    for N in [2000,4096,10000]:
        for r in range(2,51):
            cut = 3*N//(5*r)
            for ell in range(1,cut+1):
                d,b = divmod((r-1)*N+ell,r)
                assert (N+1)*(b+2)*((b+1)*d+r+1) > (r+1)*(ell+2)*(N+1+(r-1)*(ell+1))
                checks += 1
            assert sign(r,N,1)==1 and sign(r,N,cut)==-1
    print('Exact strict ratio tests',checks)
