"""Jucys–Murphy content product plus connected cycle-component inversion."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
from functools import lru_cache
from collections import Counter
from itertools import product
from math import comb,factorial
import numpy as np
from sympy import Poly, symbols
T=symbols('t')
L=48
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
@lru_cache(None)
def cont(l):
    n=sum(l)
    hooks=[a-j+sum(b>j for b in l[i+1:]) for i,a in enumerate(l) for j in range(a)]
    f=factorial(n)
    for h in hooks:f//=h # all products divide n!
    e=[1]+[0]*n
    h=[1]+[0]*L
    for i,a in enumerate(l):
        for j in range(a):
            b=j-i
            for q in range(n,0,-1):e[q]+=b*e[q-1]
            for q in range(1,L+1):h[q]+=b*h[q-1]
    return e,h,f
def zero(n):
    return [[0]*(n+1) for _ in range(L+1)]
@lru_cache(None)
def disc(m):
    n=sum(m);out=zero(n);fac=factorial(n)
    for l in parts(n):
        X=chi(l,m)
        if not X:continue
        e,h,f=cont(l)
        for j,ej in enumerate(e):
            if ej:
                w=ej*X*f
                for d in range(j,L+1):out[d][j]+=w*h[d-j]
    for row in out:
        for i,v in enumerate(row):
            assert v%fac==0
            row[i]=v//fac
    return out
@lru_cache(None)
def conn(m):
    n=sum(m);out=[r.copy() for r in disc(m)]
    if len(m)==1:return out
    C=Counter(m[1:])
    for mults in product(*(range(v+1) for v in C.values())):
        if sum(mults)==len(m)-1:continue
        choose=1;a=[m[0]];b=[]
        for (c,v),j in zip(C.items(),mults):
            a += [c]*j;b += [c]*(v-j);choose*=comb(v,j)
        f=conn(tuple(sorted(a,reverse=True)));g=disc(tuple(sorted(b,reverse=True)))
        fs=[(d,[(j,v*choose) for j,v in enumerate(row) if v]) for d,row in enumerate(f)]
        gs=[(d,[(j,v) for j,v in enumerate(row) if v]) for d,row in enumerate(g)]
        for d,row in fs:
            if not row:continue
            for e,col in gs:
                if e+d>L:break
                if not col:continue
                dst=out[d+e]
                for i,u in row:
                    for j,v in col:dst[i+j]-=u*v
    return out
def tpoly(r):
    s=[0]*len(r)
    for j,a in enumerate(r):
        if a:
            for i in range(j+1):s[i]+=a*comb(j,i)*(-1)**(j-i)
    while len(s)>1 and s[-1]==0:s.pop()
    while len(s)>1 and s[0]==0:s.pop(0)
    return s
def roots(p):
    mx=max(p)
    return np.sort_complex(np.roots(np.array([c/mx for c in p[::-1]])))
def strict_mix(p,q):
    # The unnormalized polynomials may be on very different scales.
    P,Q=sum(p),sum(q)
    mx=max(len(p),len(q))
    return [(p[i] if i<len(p) else 0)*Q+(q[i] if i<len(q) else 0)*P for i in range(mx)]
tab={}
count=0
for n in range(2,13):
    for m in parts(n):
        data=conn(m)
        for g in range(23):
            d=n+len(m)-2+2*g
            if d>L:break
            p=tpoly(data[d])
            assert min(p)>=0,(m,g,p)
            if len(p)<3:continue
            rr=roots(p)
            if max(abs(rr.imag))>1.e-7:
                P=Poly.from_list(p[::-1],T)
                if P.count_roots()!=P.degree():
                    print('non-real',m,g,p,P.count_roots(),flush=True);quit()
            tab[m,g]=[p,rr];count+=1
            prev={tuple(sorted(m[:i]+(a-1,)+m[i+1:],reverse=True)) for i,a in enumerate(m) if a>1}
            for h in prev:
                if (h,g) not in tab:continue
                q,s=tab[h,g]
                if max(abs(roots(strict_mix(p,q)).imag))<1.e-7:continue
                f=strict_mix(p,q)
                F=Poly.from_list(f[::-1],T)
                if F.count_roots()!=F.degree():
                    print('non-interlacing positive mix',h,m,g,p,q,f,F.count_roots(),flush=True);quit()
    print(n,count,flush=True)
