from fractions import Fraction as F
from itertools import product
from math import gcd,lcm
from equilateral_torus_subgroups import prime_factors

def verify(qs, positive, distinct=None):
    M=lcm(*qs)
    pts=list(product(*(range(q) for q in qs)))[1:]
    primes=prime_factors(M)
    two=tuple(q&-q for q in qs)
    twopts=list(product(*(range(q) for q in two)))
    def order(a, mods):
        return lcm(*(q//gcd(q,t) for q,t in zip(mods,a)))
    def subgroup(a, mods):
        return frozenset(tuple(t*k%q for t,q in zip(a,mods))
                         for k in range(order(a,mods)))
    cyclic=sorted({subgroup(a,two) for a in twopts},key=len,reverse=True)
    b2={}
    for K in cyclic:
        s=len(K)
        b2[K]=(F(12) if s==1 else F(4,s))+(2 if s==1 else 1)*sum(
                                            b for H,b in b2.items() if K<H)
    def weight(a):
        m=order(a,qs)
        r=F(m)
        for p in prime_factors(m): r*=F(p,p-1)
        r*=b2[subgroup(a,two)]
        for p in primes:
            if p==2: continue
            pp=[]
            for q,t in zip(qs,a):
                k=1
                while q%(p*k)==0: k*=p
                if k>1: pp.append((k,t))
            s=order(tuple(t for k,t in pp),tuple(k for k,t in pp))
            if s==1:
                r*=1-F(p**len(pp)-1,p*p-1)
            else:
                r*=F(p,(p+1)*s)
                if all(t%p==0 for k,t in pp):
                    r*=1-F(p**(len(pp)-1),p)
        return r
    ws=[weight(a) for a in pts]
    assert all(v>=0 for v in ws)==positive
    Q=lcm(*(v.denominator for v in ws))
    ws=[int(Q*v) for v in ws]
    def d2(x):
        z=[sum(a*b*(M//q) for a,b,q in zip(t,x,qs))%M for t in pts]
        return sum(w*min(i,M-i)**2 for w,i in zip(ws,z))
    ds={d2(x) for x in pts}
    assert ds=={Q*len(pts+[None])*M*M},(qs,ds)
    if distinct: assert sum(w>0 for w in ws)==2*distinct and len(set(ws)-{0})==1
    return len(pts)

cases=[
 ((2,4,8),True),((4,4,4),True),((6,12),True),((8,27),True),
 ((9,3,3),False),((3,6,6),False),((15,15),True,96),((6,30),True),
 ((25,15),True),((4,9,15),True),((27,3),True,36),((3,3,3),True,13),
]
print('p=2 verified',sum(verify(*c) for c in cases),'exact nonzero differences')
