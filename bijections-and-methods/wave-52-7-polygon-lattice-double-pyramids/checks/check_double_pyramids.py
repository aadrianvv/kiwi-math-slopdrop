#!/usr/bin/env python3
from itertools import permutations
from math import comb

def C(n,k):
    return comb(n,k) if n>=k else 0
def add(u,v):return u[0]+v[0],u[1]+v[1]
def diff(u,v):return u[0]-v[0],u[1]-v[1]
def rot60(v):return -v[1],v[0]+v[1]
def rot90(v):return -v[1],v[0]
def rot120(v):return rot60(rot60(v))
def mul(a,v):return a*v[0],a*v[1]
def polygon(P,grid,rotate,k,from_center=False):
    for x,y in permutations(P,2):
        v=diff(y,x)
        if from_center:
            if x not in grid:continue
            w=x
        else:w=y
        u=rotate(v)
        orbit=[y] if from_center else [x,y]
        for j in range(1 if from_center else 2,k):
            w=add(x if from_center else w,u)
            orbit.append(w)
            u=rotate(u)
        if set(orbit)<=grid:
            yield frozenset(orbit)
def cycle(N):
    r=[(1,0),(-1,1),(0,-1)]
    return {add(mul(a,r[j]),mul(b,r[(j+1)%3]))
            for j in range(3) for a in range(N+1) for b in range(N+1-a)}
for N in range(1,11):
    tri={(x,y) for x in range(N+1) for y in range(N+1-x)}
    square={(x,y) for x in range(N+1) for y in range(N+1)}
    hexagon={(x,y) for x in range(-N,N+1) for y in range(-N,N+1) if abs(x+y)<=N}
    centered=cycle(N)
    wanted=C(N+3,4)+7*C(N+2,4)+C(N+1,4)
    t=len(set(polygon(tri,tri,rot120,3)))
    s=len(set(polygon(square,square,rot90,4)))
    h=len(set(polygon(hexagon,hexagon,rot60,6,True)))
    z=len(set(polygon(centered,centered,rot120,3)))
    assert t==C(N+3,4) and s==(N+1)**2*((N+1)**2-1)//12 and h==C(N+1,2)**2 and z==wanted,(N,t,s,h,z,wanted)
    assert len(centered)==1+3*C(N+1,2)
    print(N,t,s,h,z)
