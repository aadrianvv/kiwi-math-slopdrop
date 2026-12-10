"""Exact earliest-embedding DP and reproducible searches for rank valleys."""
from itertools import product
import random,sys

def coeff(w):
    # F = generating polynomial for distinct subwords of suffix (max letter size M).
    # next[a] = coefficients for suffix after earliest spot admitting size a.
    m=max(w,default=0); nxt=[None]*(m+1); F=[1]
    for e in reversed(w):
        nxt[1:e+1]=[F]*e
        F=[1]+[0]*max(i+len(p)-1 for i,p in enumerate(nxt) if p is not None)
        i=1
        while i<=m:
            p=nxt[i]
            if p is None: break
            j=i+1
            while j<=m and nxt[j] is p: j+=1
            # add (x^i+...+x^(j-1))*p
            t=0
            for k in range(i,j+len(p)-1):
                a=k-i;b=k-j
                if a<len(p): t+=p[a]
                if 0<=b<len(p): t-=p[b]
                F[k]+=t
            i=j
    return F

def brute(w):
    S={()}
    for a in w:
        S|={s+(k,) for s in tuple(S) for k in range(1,a+1)}
    F=[0]*(sum(w)+1)
    for s in S: F[sum(s)]+=1
    return F

def valley(F):
    peak=False
    for i,(a,b) in enumerate(zip(F,F[1:])):
        if b<a: peak=True
        if peak and b>a:return i
    return None

if __name__=='__main__':
    tested=0
    for d in range(7):
        for w in product(range(1,5),repeat=d):
            assert coeff(w)==brute(w), w
            tested+=1
    print('independent exact cross-checks:',tested,flush=True)
    tested=0
    for d in range(1,16):
        for w in product((1,2),repeat=d):
            if w>w[::-1]:continue
            F=coeff(w)
            assert valley(F) is None,(w,F)
            tested+=1
    print('binary compositions (mod reflection) without valley:',tested,flush=True)
    r=random.Random(24393)
    for i in range(10000):
        d=r.randrange(3,60); gap=r.choice([1,1,1,2,4,8]); peak=r.randrange(4,30)
        choices=[gap,gap,gap,2*gap,peak] if i%2 else list(range(1,peak+1))
        w=tuple(r.choice(choices) for _ in range(d))
        F=coeff(w)
        if valley(F) is not None:
            print('FOUND:',w,F,flush=True);break
    else: print('seeded structured/random compositions checked:',i+1,flush=True)
