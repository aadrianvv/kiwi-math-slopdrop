"""Exact checks for residue/sign samples underlying the uniform proof."""
from fractions import Fraction as F
from math import factorial,prod,gcd
from itertools import product
from functools import lru_cache

@lru_cache(None)
def parts(n,k=None):
    if n==0:return ((),)
    if k is None:k=n
    return tuple((i,)+p for i in range(min(n,k),0,-1) for p in parts(n-i,i))
@lru_cache(None)
def chi(l,m):
    if not m:return int(not l)
    k=len(l);b=[l[i]+k-i-1 for i in range(k)]
    z=0
    for i,bi in enumerate(b):
        v=bi-m[0]
        if v<0 or v in b:continue
        c=sorted(b[:i]+b[i+1:]+[v],reverse=True)
        s=sum(v<x<bi for x in b)
        p=tuple(c[j]-k+j+1 for j in range(k) if c[j]-k+j+1)
        z+=(-1)**s*chi(p,m[1:])
    return z
def dim(l):
    hooks=[a-j+sum(b>j for b in l[i+1:]) for i,a in enumerate(l) for j in range(a)]
    return factorial(sum(l))//prod(hooks)
def A(C,u):
    t=1-1/u
    return t*prod(F(C)*u-i for i in range(1,C))/(u**(C-1)*factorial(C-1))
def brackets(d):
    D=d-1; eps=F(1,4*D*(D+1))
    return [(F(j,D)-eps,F(j,D)+eps) for j in range(1,D)]
checked=ratios=grids=0
for d in range(3,121):
    D=d-1
    grid=brackets(d)
    picked={grid[0],grid[-1],grid[len(grid)//2]}
    larger=brackets(d+1)
    for (a,b),c,e in zip(grid,larger,larger[1:]):
        assert c[1]<a<b<e[0]
        grids+=1
    for a,b in picked:
        assert A(D,a)*A(D,b)<0
        for u in (a,b):
            L=abs(F(2,factorial(d))*A(D,u))
            assert L>=F(1,(8*d**3)**d)
            for C in range(D//2+1,D):
                assert abs(A(C,u))<=abs(A(D,u))*(10*d)**(8*(D-C))
                ratios+=1
            checked+=1
print(f'{checked} exact leading-term samples, {ratios} near-pole ratios and {grids} disjoint alternating bracket tests')
# Verify the connected Möbius inversion against direct transitive enumeration
# for all profiles of degree <=4 and r<=6.
from collections import Counter
from itertools import combinations
def direct(d):
    edges=sorted(combinations(range(d),2),key=lambda q:q[1])
    out=Counter()
    def descend(p,conn,old,r,mask):
        if r and len(set(conn))==1:
            unseen=set(range(d));sizes=[]
            while unseen:
                x=min(unseen);l=0
                while x in unseen:unseen.remove(x);x=p[x];l+=1
                sizes.append(l)
            out[tuple(sorted(sizes,reverse=True)),r,mask.bit_count()]+=1
        if r==6:return
        for a,b in edges:
            if b<old:continue
            pp=list(p);pp[a],pp[b]=pp[b],pp[a]
            cc=[conn[a] if q==conn[b] else q for q in conn]
            descend(pp,cc,b,r+1,mask|(1<<b))
    descend(list(range(d)),list(range(d)),0,0,0)
    return out
# Use first part of the production script without its extensive screen.
from pathlib import Path
src=Path(__file__).resolve().with_name('scan_monotone_hurwitz.py').read_text()
space={}
exec(src.split('tab={}')[0].replace('L=48','L=6'),space)
tests=0
for d in range(2,5):
    brute=direct(d)
    for m in parts(d):
        mult=Counter(m)
        size=factorial(d)//prod(c**j*factorial(j) for c,j in mult.items())
        p=space['conn'](m)
        for r in range(1,7):
            vals=[sum(p[r][j]*(-1)**(j-i)*__import__('math').comb(j,i) for j in range(i,d+1)) for i in range(d+1)]
            for i,v in enumerate(vals):
                assert v*size==brute[m,r,i],(d,m,r,i,v,brute[m,r,i])
                tests+=1
print(f'{tests} direct transitive factorization coefficient tests')
