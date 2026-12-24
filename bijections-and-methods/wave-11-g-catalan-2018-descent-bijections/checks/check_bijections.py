"""Exhaustive check of the three bijections of Wave 11.G (Catalan words, 0-based).

For each n <= NMAX (default 11; argument 13 takes ~20 s) and each pair
(001->012, 101->120, 102->201) it checks that the map sends every Catalan word of
length n avoiding the first pattern to a Catalan word of length n avoiding the
second, with the same number of descents, injectively and onto (image size equals
the size of the target class).  For 101->120 it also checks the stated inverse.
Patterns are classical (order-isomorphic subsequences, equal letters must be equal).
"""
import sys, itertools
from functools import lru_cache
sys.setrecursionlimit(10000)
def catalan_words(n):
    if n==0: yield (); return
    def rec(w):
        if len(w)==n: yield tuple(w); return
        for c in range(w[-1]+2):
            w.append(c); yield from rec(w); w.pop()
    yield from rec([0])
def rel(a,b): return (a>b)-(a<b)
def contains(w,p):
    # length-3 patterns: choose middle j, look for i<j<k
    r01,r12,r02=rel(p[0],p[1]),rel(p[1],p[2]),rel(p[0],p[2])
    n=len(w)
    for j in range(1,n-1):
        L=set(w[:j]); R=set(w[j+1:])
        for a in L:
            if rel(a,w[j])!=r01: continue
            for c in R:
                if rel(w[j],c)==r12 and rel(a,c)==r02: return True
    return False
def des(w): return sum(1 for i in range(len(w)-1) if w[i]>w[i+1])
def raise_(w): return tuple(c+1 for c in w)
def lower(w): return tuple(c-1 for c in w)
def frf(w):  # w nonempty: w = 0 u^+ v
    j=1
    while j<len(w) and w[j]>0: j+=1
    return lower(w[1:j]), w[j:]
def const(w): return all(c==0 for c in w)
# 001 -> 012
def f001(w):
    if not w: return ()
    h=max(w)
    assert w[:h+1]==tuple(range(h+1))
    tail=w[h+1:]
    a=[0]*(h+1)
    prev=h
    for c in tail:
        assert c<=prev; a[c]+=1; prev=c
    out=[]
    for i in range(h+1): out+= [0]+[1]*a[i]
    return tuple(out)
# 101 -> 120
@lru_cache(None)
def Phi(w):
    if not w: return ()
    u,v=frf(w)
    if not u: return (0,)+Phi(v)
    if not v: return (0,)+raise_(Phi(u))
    assert const(v), ("101 branch tail not constant",w)
    q=len(v)
    return (0,)+(1,)*q+Phi(u)
@lru_cache(None)
def Phiinv(w):
    if not w: return ()
    u,v=frf(w)
    if not u: return (0,)+Phiinv(v)
    if not v: return (0,)+raise_(Phiinv(u))
    assert const(u)
    return (0,)+raise_(Phiinv(v))+(0,)*len(u)
# 102 -> 201
@lru_cache(None)
def Psi(w):
    if not w: return ()
    u,v=frf(w)
    if not u: return (0,)+Psi(v)
    if not v: return (0,)+raise_(Psi(u))
    assert max(v)<=1, ("102 branch tail not binary",w)
    if const(v): return (0,)+(1,)*len(v)+Psi(u)
    p=0
    while v[p]==0: p+=1
    q=0
    while p+q<len(v) and v[p+q]==1: q+=1
    b=v[p+q:]
    inner=(0,)*p+raise_(u)+b
    return (0,)+raise_(Psi(inner))+(0,)*q
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 11
for (P,Q,F,name) in [((0,0,1),(0,1,2),f001,'001->012'),((1,0,1),(1,2,0),Phi,'101->120'),((1,0,2),(2,0,1),Psi,'102->201')]:
    for n in range(NMAX+1):
        A=[w for w in catalan_words(n) if not contains(w,P)]
        B=set(w for w in catalan_words(n) if not contains(w,Q))
        img={}
        for w in A:
            x=F(w)
            assert len(x)==n and x in B, (name,w,x)
            assert des(x)==des(w), (name,'des',w,x)
            assert x not in img, (name,'collision',w,img[x],x)
            img[x]=w
        assert len(img)==len(B), (name,n,len(img),len(B))
        if name=='101->120':
            for x,w in img.items(): assert Phiinv(x)==w
        print(name,'n=%d'%n,'#A=%d'%len(A),'#B=%d'%len(B),'bijective, des-preserving')
