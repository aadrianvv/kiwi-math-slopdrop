#!/usr/bin/env python3
"""Replay nontrivial numeric inequalities in the analytic threshold with rationals."""
from fractions import Fraction as Q
from math import factorial, prod

def q(x):
    return Q(str(x))
# Certified outward rational bounds for x**(a/b); no real floating point
# arithmetic: comparison at each step is made after raising to power b.
def root_bounds(x,a,b):
    if a<0:
        l,u=root_bounds(x,-a,b)
        return 1/u,1/l
    target=x**a
    upper=Q(1)
    while upper**b < target:
        upper*=2
    lower=Q(0)
    for _ in range(90):
        mid=(upper+lower)/2
        if mid**b < target:
            lower=mid
        else:
            upper=mid
    return lower,upper

def low(x,a,b):
    return root_bounds(Q(x),a,b)[0]
def upp(x,a,b):
    return root_bounds(Q(x),a,b)[1]

pil,pih=q("3.14159"),q("3.14160")
for nu in range(2,6):
    v=0
    for ell in range(1,7):
        a=Q(prod(4*nu**2-(2*j-1)**2 for j in range(1,ell+1)),factorial(ell)*8**ell)
        v+=abs(a)/150**ell
    assert v<q("0.086")

for j,cut in [(1,"2.94"),(2,"1.58"),(3,"2.12"),(4,None)]:
    twice_e=2*j+3
    # rho0=2**(-3/2), e=j+3/2
    leading_u=upp(2,3*twice_e,4)
    leading_l=low(2,3*twice_e,4)
    tail_u=8*upp(Q(4,3),twice_e,2)*(1+Q(2,twice_e-4))
    c_u=Q(factorial(j),2**(j+1))*upp(2,2*j+1,4)/pil**(j+1)
    c_l=Q(factorial(j),2**(j+1))*low(2,2*j+1,4)/pih**(j+1)
    if cut is not None:
        assert q("1.1")*c_u*(leading_u+tail_u)<q(cut)
    else:
        assert tail_u/leading_l<q(".165")
        assert c_l*leading_l/576>q(".0061")

assert q("1.1")*32*34*upp(2,3,4)/(8*pil**2)<26
assert q(".0061")*(q(".99")-q(".1")-q("1.1")*q(".165"))>q(".0043")
assert q(".0043")*low(q(".95"),9,4)>q(".0038")
assert q(".08")*upp(q("1.001"),7,4)<q(".081")
assert q(".4")*upp(q("1.001"),5,4)+q(".2")*upp(q("3.001"),5,4)<q("1.20")
assert q("4.1")*upp(q("1.001"),3,4)+q("2.25")*upp(q("3.001"),3,4)<10
assert q(".081")/100+q("1.20")/10000+Q(10,1000000)+Q(61,100000)<q(".0038")
print("All analytic numeric comparisons certified with outward rational bounds.")
