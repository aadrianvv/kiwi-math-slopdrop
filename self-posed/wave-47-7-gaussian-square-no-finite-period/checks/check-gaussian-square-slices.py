"""Brute-force versus exact row intervals; fixed-height linear coefficient."""
from fractions import Fraction as F
from math import floor,ceil

def slice_count(u,v,N):
    A,B=F(u,N),F(v,N)
    S=0
    for j in range(floor(A+B)+1):
        left=-B*j/A if j<=A else -B+A*(j-A)/B
        right=A*j/B if j<=B else A-B*(j-B)/A
        S+=floor(right)-ceil(left)+1
    return S

def point_count(u,v,N):
    norm=u*u+v*v
    return sum(0<=N*(u*x+v*y)<=norm and 0<=N*(u*y-v*x)<=norm
               for y in range((u+v)//N+1) for x in range((-v)//N,u//N+1))

def coeff(u,v,N):
    r,s=F(u%N,N),F(v%N,N)
    return (s*(1-2*r)+max(0,s+r-1)-max(0,s-r))/v

tests=0
for N in range(2,7):
    for v in range(1,12):
        for u in range(v+1,60):
            assert slice_count(u,v,N)==point_count(u,v,N);tests+=1
        for r in range(N):
            errors=[abs(slice_count(u,v,N)-F(u*u+v*v,N*N)-u*coeff(u,v,N))
                    for u in range(1200+r,1300+r,N)]
            assert max(errors)<2*v+N+5
print(tests,"direct point-count comparisons and uniform bounded residual observed in each tested residue.")
for v in [1,4,7,10]:
    u=30001
    print(u,v,float((slice_count(u,v,3)-F(u*u+v*v,9))/u),float(coeff(u,v,3)))
