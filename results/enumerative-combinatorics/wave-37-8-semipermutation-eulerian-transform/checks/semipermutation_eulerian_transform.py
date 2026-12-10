from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial
from functools import cache

@cache
def rank(k,j):
    if k==1:return (1,)
    p=[0]*k
    for i in range(1,k):
        for d,c in enumerate(rank(k-1,i)):p[d+(i<j)]+=c
    return tuple(p)

@cache
def A(n):
    if not n:return (1,)
    return tuple(sum(rank(n,j)[i] for j in range(1,n+1)) for i in range(n))

def b(n,k):
    p=[0]*n
    for j in range(1,k+1):
        for h in range(n-k+1):
            m=comb(j-1+n-k-h,j-1)*comb(k-j+h,k-j)
            for d,c in enumerate(rank(k,j)):p[d+h]+=m*c
    return p

def formula(n,k):
    p=list(A(n))
    for r in range(2,n-k+1):
        for j in range(1,r):
            for d,a in enumerate(A(n-r)):p[j+d]-=comb(n,r)*a
    return p

def brute(n,k):
    p=[0]*n
    for a in permutations(range(n),k):
        d=sum(u>v for u,v in zip(a,a[1:]))
        d+=sum(v>a[0] for v in set(range(n)).difference(a))
        p[d]+=1
    return p

def gamma(p):
    d=len(p)-1
    g=[]
    for j in range(d//2+1):
        g.append(p[j]-sum(g[i]*comb(d-2*i,j-i) for i in range(j)))
    return g

def val(p,z):
    return sum(c*z**i for i,c in enumerate(p))

count=0
for n in range(1,33):
    for k in range(1,n+1):
        a=b(n,k)
        assert a==formula(n,k)
        assert sum(a)==factorial(n)//factorial(n-k)
        assert a==a[::-1]
        if n<=8: assert a==brute(n,k)
        if k>=2:
            L=n-k
            EX=Q(sum(i*c for i,c in enumerate(a)),sum(a))
            VAR=Q(sum(i*i*c for i,c in enumerate(a)),sum(a))-EX**2
            assert VAR==Q(n+1+L*(L-1),12)
        for t in (0,-1,1,2):
            # For the EGF use y(F(x)-F(y))/(x-y) coefficient a_(L+k)
            # multiplied by exp(x)/F(x) = 1 - C(x).
            L=n-k
            h=Q(val(A(n),t),factorial(n))
            for r in range(2,L+1):
                h-=Q(sum(t**j for j in range(1,r)),factorial(r))*Q(val(A(n-r),t),factorial(n-r))
            assert h==Q(val(a,t),factorial(n))
        count+=1
for n in range(3,34):
    for L in (2,3):
        if n<=L:continue
        g=gamma(b(n,n-L))
        if (n,L) in [(4,2),(6,2),(8,2)]:
            if n==4:assert g==[1,2]
            if n==6:assert g==[1,37,16] and g[1]**2>4*g[0]*g[2]
            if n==8:
                signs=[val(g,x)>0 for x in (-10,-9,Q(-1,10),0)]
                assert signs==[False,True,False,True]
        else:
            assert g[-1]<0
print(count,'pairs through n=32 checked; brute force through n=8; all defect signs through n=33')
