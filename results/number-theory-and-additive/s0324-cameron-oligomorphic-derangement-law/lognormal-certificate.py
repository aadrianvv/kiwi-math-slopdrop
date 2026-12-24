from fractions import Fraction as Q
from math import factorial
scale=10**24
def fl(x): return x.numerator*scale//x.denominator
def bd(lo,hi): return Q(fl(lo),scale), Q(-fl(-hi),scale)
def ex(t):
    if t<0:
        a,b=ex(-t); return bd(1/b,1/a)
    j=0
    while t>1: t/=2; j+=1
    s=sum((t**k/Q(factorial(k)) for k in range(25)),Q(0))
    lo,hi=bd(s,s+2*t**25/Q(factorial(25)))
    for _ in range(j): lo,hi=bd(lo*lo,hi*hi)
    return lo,hi
def ei(v): return ex(v[0])[0],ex(v[1])[1]
def sc(v,r): return tuple(sorted(x*r for x in v))
def mul(v,w):
    a=[x*y for x in v for y in w]; return bd(min(a),max(a))
a=2*sum((Q(1,3**(2*k+1)*(2*k+1)) for k in range(30)),Q(0))
a=bd(a,a+Q(3,3**61))
r=(Q('0.7071067811865475244008'),Q('0.7071067811865475244010'))
assert r[0]**2 < Q(1,2) < r[1]**2
zero=(Q(0),Q(0)); one=(Q(1),Q(1))
sine=[zero,r,one,r,zero,sc(r,-1),sc(one,-1),sc(r,-1)]
lo=hi=Q(0)
for i in range(-80,81):
    if i%4==0: continue
    x=Q(i,8)
    term=mul(mul(ei(sc(a,-x*x/2)),ei(sc(ei(sc(a,x-Q(1,2))),-1))),sine[i%8])
    lo+=term[0]/8; hi+=term[1]/8
assert Q(7,10**8) < lo < hi < Q(8,10**8)
