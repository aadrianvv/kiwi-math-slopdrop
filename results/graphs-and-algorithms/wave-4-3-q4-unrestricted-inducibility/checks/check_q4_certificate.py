from fractions import Fraction as Q
from math import comb

# Dictionaries from (exponent of X, exponent of Y) to rational coefficient.
def const(c): return {(0,0):Q(c)}
def plus(*polys):
    r={}
    for p in polys:
        for i,v in p.items(): r[i]=r.get(i,Q(0))+v
    return r
def neg(p): return {i:-v for i,v in p.items()}
def mul(a,b):
    r={}
    for (i,j),u in a.items():
        for (k,l),v in b.items():
            z=(i+k,j+l)
            r[z]=r.get(z,Q(0))+u*v
    return r
def prod(*ps):
    r=const(1)
    for p in ps:r=mul(r,p)
    return r

for i in range(2):
    for j in range(2):
        t={(0,0):Q(i,8),(1,0):Q(1,8)}
        z={(0,0):1+Q(3*j,2),(0,1):Q(3,2)}
        x=plus(const(Q(3,4)),mul(t,plus(const(1),neg(z))))
        p=plus(const(Q(5,16)),prod(const(Q(9,2)),t),prod(const(8),t,t),
               prod(const(4),t,t,t),
               neg(prod(const(4),t,x,x,z,plus(const(4),neg(z)))))
        assert all((a<=3 and b<=4) or c==0 for (a,b),c in p.items())
        bs=[sum(p.get((a,b),0)*Q(comb(k,a),comb(3,a))*Q(comb(l,b),comb(4,b))
                for a in range(k+1) for b in range(l+1))
            for k in range(4) for l in range(5)]
        assert min(bs)>0
        print(i,j,min(bs))
