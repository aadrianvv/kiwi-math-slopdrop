#!/usr/bin/env python3
"""Exact rational checks for the trimmed portable-forest certificate."""
from fractions import Fraction as F
from math import factorial

c, beta = F("2.7537"), F(".117")
y0, y1, y2 = F(".1312"), F(".20"), F(".31")
checks = [
    (c * (1-beta)**2, 1/beta, F(".012")),
    (c * (1-2*y0), 1/y0, F(".0007")),
    (c * (1-beta/2-y0-y1), 1/y1, F(".368")),
    (c * (1-beta-2*y1), 1/y2, F(".555")),
    (c * (1-y0**2)-1, 2*c, F(".0011")),
]
for x, threshold, margin in checks:
    assert x>0 and sum(x**j/factorial(j) for j in range(15)) - threshold > margin
assert 2*c*beta < F(".645")

def log_interval(t):
    x = (t-1)/(t+1)
    s = 2*sum(x**(2*j+1)/(2*j+1) for j in range(61))
    r = 2*abs(x)**123/(123*(1-x*x))
    return s-r, s+r

a,b = F(".11658"), F(".11660")
la,ua = log_interval(a)
lb,ub = log_interval(b)
assert 3*(1-a)+(1+2*a)*ua < F("-.0000197")
assert 3*(1-b)+(1+2*b)*lb > F(".0000457")
assert (1-b)/b + 2*la > 0
assert -ub/(1-b)**2 > F("2.75373") > c
print("Exact portable-root, heterogeneous-wave, certificate-rate, and c2 brackets passed.")
