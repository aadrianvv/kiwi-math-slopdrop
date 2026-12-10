#!/usr/bin/env python3
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def marg(a,b):
    f=[Q(0)]*16
    def posquad(x): return max(x,Q(0))**2/2
    for e,(u0,u1) in enumerate([(Q(0),1-a),(1-a,Q(1))]):
        for f0,(v0,v1) in enumerate([(Q(0),1-b),(1-b,Q(1))]):
            s=u1-u0; t=v1-v0
            def area(w):
                w-=u0+v0
                return posquad(w)-posquad(w-s)-posquad(w-t)+posquad(w-s-t)
            cut=[1,1-a+e,1-b+f0,1-a-b+e+f0]
            div=sorted(set([u0+v0,u1+v1]+cut))
            for lo,hi in zip(div,div[1:]):
                mask=sum(1<<j for j,T in enumerate(cut) if (lo+hi)/2<T)
                f[mask]+=area(hi)-area(lo)
    assert sum(f)==1 and min(f)>=0
    return f


def torus(rows):
    a,b=len(rows),len(rows[0]); C=Counter()
    for i,j in product(range(a),range(b)):
        C[sum(int(rows[(i+r)%a][(j+s)%b])*2**k for k,(r,s) in enumerate(product(range(2),repeat=2)))]+=1
    return [Q(C[k],a*b) for k in range(16)]


def combine(*terms):
    return [sum(weight*F[i] for weight,F in terms) for i in range(16)]


C=combine((Q(1,2),torus([[0]])),(Q(1,2),torus([[1]])))
D=torus(['0011','0110','1100','1001'])
F1=combine((Q(1,2),C),(Q(1,2),torus([[1],[0]])))
B12=torus(['1110','1000'])
F2=combine((Q(1,2),torus(['10','00'])),(Q(1,2),torus(['01','11'])))
for l in range(2,31):
    r=[[int(i+j<l) for j in range(l+1)] for i in range(l)]
    q=torus(r)
    count={i:(j*l*(l+1)) for i,j in enumerate(q) if j}
    assert [count.get(i,0) for i in (1,7,10,12,4,13)]==[l-1,l-1,l,l-2,1,1]
    assert set(count)<={0,1,4,7,10,12,13,15}

def R(l):
    p=[Q(0)]*16
    for i in (1,7,10,12): p[i]=Q(l-1,l*(l+1))
    for i in (2,4,11,13): p[i]=Q(1,2*l*(l+1))
    p[0]=p[15]=(1-sum(p))/2
    return p

def diag(a):
    s=a*(1-2*a)
    if a==0: return C
    if a<=Q(1,3):
        m=1/a-1; lo=m.numerator//m.denominator
        weights=[(a*a*(lo+1-m)*lo*(lo+1),R(lo)),
                 (a*a*(m-lo)*(lo+1)*(lo+2),R(lo+1)),
                 (2*a*a,D)]
    else:
        weights=[(6*s,R(2)),(2*s,D),(4*(a*a-s),F2)]
    weights.append((1-sum(w for w,x in weights),C))
    assert min(w for w,x in weights)>=0
    return combine(*weights)

checked=0
for n in range(1,26):
    for i in range(n+1):
        for j in range(i,n+1):
            a=Q(i,2*n);b=Q(j,2*n)
            l0=1-2*b;l1=2*(b-a);l2=2*a
            t=l0+l2
            out=combine((t*t,diag(l2/(2*t)) if t else C),((l1*l1+2*l0*l1),F1),(2*l1*l2,B12))
            assert marg(a,b)==out,(a,b,marg(a,b),out)
            checked+=1
print(f"Passed {checked} exact chamber decompositions and 29 directly enumerated rectangle tori.")
