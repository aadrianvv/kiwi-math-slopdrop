"""Rigorous profile bounds. Run with Python 3 and python-flint 0.9.0."""
from math import comb
from fractions import Fraction as Q
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Enable assertions for this certificate")

ctx.prec = 180
a = Q(1397201, 10**6)
p = [Q(t,10**6) for t in (441359,-495078,779391,-1014503,689480,-190702)]
p = [1-sum(p)] + p
H = [z*(a+i) for i,z in enumerate(p)]
S = [z*(a+i-1) for i,z in enumerate(H)]
V = [z*(a+i-2) for i,z in enumerate(S)]
T = [x-y for x,y in zip([0]+[v+s for v,s in zip(V,S)],V+[0])]

def bernstein(c):
    n=len(c)-1
    return [sum(c[j]*Q(comb(k,j),comb(n,j)) for j in range(k+1))
            for k in range(n+1)]
assert all(1 < v < 2 for v in bernstein(H))
assert all(0 < v < 2 for v in bernstein(S)+bernstein(T))
assert sum(H)==Q(1431753,10**6)

def ball(x):
    return arb(x.numerator)/x.denominator
def poly(c,u):
    y=c[-1]
    for v in c[-2::-1]:
        y=y*u+v
    return y
M=ball(sum(H))
hcoef=list(map(ball,H))
pcoef=list(map(ball,p))
b=ball(a-1)

def values(x):
    if x==0:
        return arb(0),arb(1),arb(0)
    if x>=40:
        return M+arb("0 +/- 1e-14"),M+arb("0 +/- 1e-14"),arb("1 +/- 1e-14")
    v=(-x).exp()
    u=1-v
    power=u**b
    F=power*u*poly(pcoef,u)
    return power*poly(hcoef,u),(1-F)/v,F

def bounds(x,grid):
    h,g,f=values(x)
    vals=[values(x*t) for t in grid]
    w=[y[0]*z[1] for y,z in zip(vals,reversed(vals))]
    low,high=arb(0),arb(0)
    for i in range(0,len(w)-1,2):
        width=grid[i+2]-grid[i]
        low+=(w[i]+w[i+2])*width/2
        high+=w[i+1]*width
    return (f*g/x+low)/(2*h),(f*g/x+high)/(2*h)

def run():
    n=48
    t=[Q(i*i,2*n*n) for i in range(n+1)]
    t=t+[1-u for u in t[-2::-1]]
    grid=list(map(ball,[z for x,y in zip(t,t[1:]) for z in (x,(x+y)/2)]+[Q(1)]))
    x=arb(1)/100000
    ratio=arb(501)/500
    lo=arb(71555)/100000
    hi=arb(715968)/1000000
    count=0
    while True:
        l,u=bounds(x,grid)
        assert l>lo and u<hi,(x,l,u)
        count+=1
        if x>100000:
            break
        x*=ratio
    print("verified grid points",count)
if __name__=="__main__":
    run()
