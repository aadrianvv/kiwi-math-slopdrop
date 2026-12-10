"""Exact dyadic interval verification; uses no floating-point predicates."""
from fractions import Fraction as Q

def shift(x, k): return (x[0]+k, x[1]+k)
def scale(x, k): return (x[0]*k,x[1]*k) if k>=0 else (x[1]*k,x[0]*k)
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def sub(x,y): return (x[0]-y[1],x[1]-y[0])
def mul(x,y):
    a,b,c,d=x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]
    return (min(a,b,c,d),max(a,b,c,d))
def sq(x):
    a,b=x[0]**2,x[1]**2
    return (0 if x[0]<=0<=x[1] else min(a,b),max(a,b))
def zero(x): return x[0]<=0<=x[1]

def p(x):
    t=sq(x)
    return mul(t,shift(mul(t,shift(scale(t,72),-72)),19))
def d(x):
    t=sq(x)
    return mul(x,shift(mul(t,shift(scale(t,432),-288)),38))
def dd(x):
    t=sq(x)
    return shift(mul(t,shift(scale(t,2160),-864)),38)
def mean(x,f,g):
    c=(x[0]+x[1])/2
    return add(f((c,c)),mul(shift(x,-c),g(x)))
def pt(x): return mean(x,p,d)
def dt(x): return mean(x,d,dd)

N=1024
X=[(Q(2*i-N,N),Q(2*i+2-N,N)) for i in range(N)]
PX=list(map(pt,X))
nodes=[None]*N+list(zip(X,PX))
for j in range(N-1,0,-1):
    (l,_),L=nodes[2*j]
    (_,h),R=nodes[2*j+1]
    nodes[j]=((l,h),(min(L[0],R[0]),max(L[1],R[1])))

neighbors=[]
for i,x in enumerate(X):
    px=PX[i]
    nbs=[]
    S=[1]
    while S:
        a=S.pop()
        y,py=nodes[a]
        if not zero(shift(add(scale(sq(sub(y,x)),11),scale(sq(sub(py,px)),16)),-11)):
            continue
        if a>=N:
            nbs.append(a-N)
        else:
            S.extend((2*a+1,2*a))
    neighbors.append(nbs)

from functools import lru_cache
@lru_cache(None)
def ranges(a,b):
    y=(X[a][0],X[b][1])
    return y,pt(y),dt(y),dd(y)

def cap(i, a, b):
    y,py,dp,ddp=ranges(a,b)
    delta=sub(py,PX[i])
    if not zero(add(scale(sub(y,X[i]),22),scale(mul(delta,dp),32))):
        return 1
    if not zero(shift(scale(add(sq(dp),mul(delta,ddp)),32),22)):
        return 2
    return 4  # refuse to remove, not a purported upper bound on the roots

on=set(range(N))
while on:
    keep=set()
    for i in sorted(on):
        a,b=None,None
        count=0
        for j in neighbors[i]:
            if j not in on: continue
            if a is None:
                a=b=j
            elif j==b+1:
                b=j
            else:
                count+=cap(i,a,b)
                a=b=j
        if a is not None: count+=cap(i,a,b)
        if count>3: keep.add(i)
    print(len(on),'->',len(keep),flush=True)
    assert keep < on, 'peeling did not complete'
    on=keep
