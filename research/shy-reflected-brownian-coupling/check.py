#!/usr/bin/env python3
"""Independent integer consistency checks, not a proof of the stochastic statements."""
from itertools import product
from math import gcd


def rotation_numerator(a,b,c,d):
    return ((a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)),
            (2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)),
            (2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d))


def mul(a,b):
    return tuple(tuple(sum(u*v for u,v in zip(row,col)) for col in zip(*b))
                 for row in a)


def tr(a):
    return sum(a[i][i] for i in range(3))


def diagonal(x,y,z):
    return ((x,0,0),(0,y,0),(0,0,z))


def det(a):
    (x,y,z),(b,c,d),(e,f,g)=a
    return x*(c*g-d*f)-y*(b*g-d*e)+z*(b*f-c*e)


def transpose(a):
    return tuple(zip(*a))


def conjugate(r,x):
    return mul(mul(r,x),transpose(r))


tested=boundary=repeated=simple=tie=0
for quat in product(range(-14,15),repeat=4):
    if gcd(*quat)!=1 or quat<tuple(-q for q in quat):
        continue
    n=sum(q*q for q in quat)
    r=rotation_numerator(*quat)  # Actual rotation is r/n
    tested+=1
    assert 2*r[0][0]>=tr(r)-n
    if 3*r[0][0]!=n:
        continue
    boundary+=1
    assert mul(r,transpose(r))==diagonal(n*n,n*n,n*n)
    assert det(r)==n**3
    r1=mul(r,diagonal(-1,1,-1))
    r2=mul(r,diagonal(-1,-1,1))
    assert tr(r1)+tr(r2)==-2*r[0][0]
    tie+=tr(r1)==tr(r2)
    s=max([r1,r2],key=tr)
    assert det(s)==n**3
    assert 3*s[0][0]==-n
    assert 3*tr(s)>=-n
    # Test repeated and simple lower spectra. Scale by 30:
    # Frobenius distance from the central diagonal is 0 or sqrt(2)/30.
    for delta in [0,1]:
        x=diagonal(20,-10+delta,-10-delta)
        assert conjugate(r,x)==conjugate(s,x)
        if delta:
            simple+=1
        else:
            repeated+=1
print("Primitive rotations:",tested,"threshold cases:",boundary,"ties:",tie)
print("Repeated spectra:",repeated,"simple spectra:",simple)
assert boundary and tie and simple==repeated

# All off-diagonal sign patterns induced on the trace-zero symmetric space.
admissible=0
for a,b,c in product([-1,1],repeat=3):
    rank_one=(det(((1,a,b),(a,1,c),(b,c,1)))==0)
    possible=any((a,b,c)==(x*y,x*z,y*z)
                 for x,y,z in product([-1,1],repeat=3))
    assert rank_one==possible==(a*b*c==1)
    admissible+=possible
print("Diagonal sign actions:",admissible,"out of 8")

