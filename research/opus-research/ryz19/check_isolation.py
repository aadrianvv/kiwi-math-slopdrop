"""Exact rational check of Lemma 7 for l<=300 and small n: Z_l(sqrt(3/(n+2)))=0 iff l=3."""
from val3 import S
for n in (3,5,6,8,9,12,14,15,17,18):
    print(n,[l for l in range(301) if S(l,n)==0])
