"""Exact replay of 8/12 quartic blocks on finite inputs (Python 3)."""
from collections import Counter
from math import gcd

def binary(A,a,b):
    return Counter(a*x-b*y for x in A for y in A)

def full_count(g,n):
    return sum(k*g[n-d] for d,k in g.items())

def clean(g,n):
    return all(not (d>0 and g[n-d] and k%2) for d,k in g.items())

tried = 0
for a in range(1,8):
    for b in range(1,8):
        if gcd(a,b)!=1 or a in (b,2*b) or b==2*a:
            continue
        E = {1,3,7,10}
        g = binary(E,a,b)
        safe = [n for n in range(1,55) if clean(g,n)]
        for n in safe[:6]:
            for P,Q,want in [([0,1],[0,1,2],8),([0,1,2,4],[0,2,3],12)]:
                H,T,U = 16, 10**4, 10**3
                if b%2:
                    r = n*pow(2*a,-1,b)%b if b>1 else 0
                    s,v = 0,(2*a*r-n)//b
                    packet = [b*(T+H+p)*U+r for p in P]
                    packet += [a*(T+q)*U+s for q in Q] + [a*(T+2*H)*U+v]
                else:
                    s = -n*pow(2*b,-1,a)%a if a>1 else 0
                    r,v = 0,(n+2*b*s)//a
                    packet = [b*T*U+r]+[b*(T+2*H+q)*U+v for q in Q]
                    packet += [a*(T+H+p)*U+s for p in P]
                assert len(set(packet)) == len(packet) and min(packet)>max(E)
                gn = binary(E|set(packet),a,b)
                assert full_count(gn,n) == full_count(g,n)+want
                assert clean(gn,n)
                assert all(full_count(gn,m)==full_count(g,m) for m in range(1,55) if m!=n)
                tried += 1
print(f'{tried} exact filler placements passed')
