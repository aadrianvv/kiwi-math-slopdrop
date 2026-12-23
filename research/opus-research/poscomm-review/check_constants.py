# exact-rational/log check that all constants of Lemma 2 close for an explicit m. log2 arithmetic with large margins.
from math import *
def check(M,q,R):
    s=ceil(700*M*M*q*q); lg=log2
    rI=3*s/(128*q*M*M); rII=3*s/(128*M*M*q*q); assert min(rI,rII)>=16 and rI/4>=4 and s/(32*q)>21
    lm=lg(464*M*M*q*q)+s+lg(R)               # log2 m
    lN=lg(s)+lg(q)+lm; lL=3*lN
    x=lg(116*M*M*q*q)-lm; y=lg(464*M*M*q*q)-lm
    p1=[-21*lg(e), lN+lg(R)+16*x, lg(R)+s+4*y]; assert max(p1)+lg(3)<=-9*lg(e)
    assert lL+lg(R)+16*x<=-9*lg(e)
    # union: 2N^2 log(16M^2N+1)+log 3 < 2.3 N^3  <=> lg2+... 
    assert 1+lg((lN+lg(16*M*M)+1)*log(2)+2)<lg(2.3)+lN-1
    return s,lm
for M in (1,1.5,2,5,20):
    for q in (2,3,10,1000,10**6):
        for R in (2,3,82,10**4): check(M,q,R)
print("constants close with m = 464 M^2 q^2 R 2^s")
assert e*128/3<116 and 3-log(2)>2.3
