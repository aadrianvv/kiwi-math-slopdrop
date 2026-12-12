"""Outward-rounded rational bounds for two values of the last-border profile."""
from fractions import Fraction as Q
D=2**120

def down(x):
    return int(x*D)/Q(D)

def up(x):
    return -((-x*D)//1)/Q(D)

def value(y):
    # x_j=y 2^j, -30 <= j <=5. First enclosure by alternating series.
    x=y/2**30
    lo=1-x+x**2/2-x**3/6
    hi=lo+x**4/24
    E={}
    for j in range(-30,6):
        E[j]=lo,hi
        lo,hi=down(lo**2),up(hi**2)
    # e^{-64} < 2^{-64}; omitted product factors cost <= 2^{-63}.
    p,q=1-Q(1,2**63),Q(1)
    lower=Q(0)
    upper=y/2**30+Q(1,2**63)
    for j in reversed(E):
        lo,hi=E[j]
        p,q=down(p*(1-hi)),up(q*(1-lo))
        lower+=p*lo**3
        upper+=q*hi**3
    return lower,upper

for y,a,b in [(Q(1),1020128,1020129),(Q(3,2),1020064,1020065)]:
    lo,hi=value(y)
    assert Q(a,10**7)<lo<=hi<Q(b,10**7)
    print(y, a, b, 'in units of 10^(-7)')
