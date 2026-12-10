from collections import defaultdict, Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial, prod

states = tuple(product((0,1), repeat=2))
edges = [[(3*(p[0]-q[0]+1)+p[1]-q[1]+1, (-1)**sum(q))
          for q in states] for p in states]

def profile_coefficients(n):
    z = (0,)*9
    trace = defaultdict(int)
    for start in range(4):
        u = {(start,z):1}
        for _ in range(n):
            v = defaultdict(int)
            for (p,m), a in u.items():
                if not a:
                    continue
                for q,(i,s) in enumerate(edges[p]):
                    mm=m[:i]+(m[i]+1,)+m[i+1:]
                    v[q,mm] += s*a
            u = v
        for (q,m),a in u.items():
            if q==start: trace[m] += a
    return trace

def second_moment(n):
    nfact=factorial(n)
    return Fraction(sum(t*t*prod(factorial(k) for k in m)
                        for m,t in profile_coefficients(n).items()), nfact)

def cycle_coefficients(cycle):
    n=len(cycle)
    out=Counter()
    for b in product((0,1),repeat=n):
        a=[0]*n
        for i,v in enumerate(cycle):
            a[v]=1-b[i]+b[i-1]
        out[tuple(a)]+=(-1)**sum(b)
    return {a:s for a,s in out.items() if s}

def brute(n):
    c=cycle_coefficients(tuple(range(n)))
    value=0
    for tail in permutations(range(1,n)):
        d=cycle_coefficients((0,)+tail)
        value+=sum(s*d.get(a,0) for a,s in c.items())**2
    return Fraction(value, factorial(n-1))

if __name__ == '__main__':
    for n in range(2, 11):
        q = second_moment(n)
        if n <= 7:
            assert q == brute(n)
        diag = (1+(-1)**n)**4 + sum(Fraction(4*comb(n,2*k),comb(2*k,k))
                                     for k in range(1,n//2+1))
        assert q >= diag
        print(n, q, float(q), float(diag))
