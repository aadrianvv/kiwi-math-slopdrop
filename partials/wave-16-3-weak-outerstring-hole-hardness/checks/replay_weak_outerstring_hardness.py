"""Exact disk-to-hole construction checks through the roadmap stage."""
from fractions import Fraction as F
from itertools import combinations
from math import floor
from random import Random
r=Random(16162)

def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(x,t):return tuple(a*t for a in x)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def d2(x,y):return dot(sub(x,y),sub(x,y))
def cross(x,y):return x[0]*y[1]-x[1]*y[0]
def orient(a,b,c):return cross(sub(b,a),sub(c,a))
def sides(K):return list(zip(K,K[1:]+K[:1]))
def hull(pts):
    pts=sorted(set(pts))
    def half(it):
        out=[]
        for q in it:
            while len(out)>1 and orient(*out[-2:],q)<=0:out.pop()
            out.append(q)
        return out
    return half(pts)[:-1]+half(reversed(pts))[:-1]
def near(p,w):return [add(p,(w*x,w*y)) for x,y in [(-1,-1),(1,-1),(1,1),(-1,1)]]
def inpoly(p,K,strict):return all(orient(a,b,p)>0 if strict else orient(a,b,p)>=0 for a,b in sides(K))
def clip(p,q,c,w):
    lo,hi=F(0),F(1)
    for x,y,u in zip(p,q,c):
        if x==y:
            if abs(x-u)>=w:return None
            continue
        a,b=sorted((F(u-w-x,y-x),F(u+w-x,y-x)))
        lo=max(lo,a);hi=min(hi,b)
    if lo>=hi:return None
    d=sub(q,p)
    return lo,hi,add(p,scale(d,lo)),add(p,scale(d,hi))
def sidet(c,w,p):
    z=sub(p,c);x,y=z
    if y==-w:return x+w
    if x==w:return 3*w+y
    if y==w:return 5*w-x
    assert x==-w
    return 7*w-y
def detour(p,q,obstacles,w):
    cuts=[]
    for c in obstacles:
        z=clip(p,q,c,w)
        if z is not None:cuts.append((*z,c))
    out=[p]
    for lo,hi,a,b,c in sorted(cuts):
        corners=near(c,w)
        start,end=sidet(c,w,a),sidet(c,w,b)
        if end<start:end+=8*w
        between=[]
        for j in range(8):
            if start<j*2*w<end:between.append(corners[j%4])
        out.extend([a,*between,b])
    out.append(q)
    return [p for i,p in enumerate(out) if i==0 or p!=out[i-1]]

graphs=routecount=edges_checked=0
for z in range(70):
    if z%7==0:
        pp=[(F(0),F(0)),(F(2),F(0)),(F(4),F(0)),(F(1),F(0)),(F(0),F(2))]
    else:
        pp=list(dict.fromkeys((F(r.randrange(-12,13),4),F(r.randrange(-12,13),4)) for i in range(6)))
    n=len(pp);Q=list(combinations(range(n),2))
    E=[(i,j) for i,j in Q if d2(pp[i],pp[j])<=4]
    cells=[tuple(floor(x)+F(1,2) for x in p) for p in pp]
    m={(i,j):scale(add(pp[i],pp[j]),F(1,2)) for i,j in E}
    gap=min([d2(pp[i],pp[j])-4 for i,j in Q if (i,j) not in E]+[F(1)])
    eps=min(F(1,4096),gap/100)
    K=[hull([v for p in [cells[i],pp[i]]+[m[e] for e in E if i in e] for v in near(p,eps)]) for i in range(n)]
    lines=[(a,b) for k in K for a,b in sides(k)]
    chosen=[]
    def generic(p):
        for j in range(1,len(lines)+len(chosen)+2):
            q=add(p,(eps*F(j,10000),eps*F(j*j,10000000)))
            if max(abs(x) for x in sub(q,p))>=eps/2:break
            if q not in chosen and all(orient(a,b,q)!=0 for a,b in lines):
                chosen.append(q);return q
        # Always enough points on a tiny parabola after accounting for at most two hits per line.
        M=2*len(lines)+len(chosen)+2
        for j in range(1,M+1):
            t=F(j,3*M)
            q=add(p,(eps*t,eps*t*t))
            if q not in chosen and all(orient(a,b,q)!=0 for a,b in lines):
                chosen.append(q);return q
        assert False
    qholes={c:generic(c) for c in sorted(set(cells))}
    qmark={e:generic(m[e]) for e in E}
    w=eps/32
    while not (all(max(abs(x) for x in sub(a,b))>4*w for a,b in combinations(chosen,2))
               and all(all(orient(a,b,q)*orient(a,b,v)>0 for v in near(q,2*w))
                       for q in chosen for a,b in lines)):w/=2
    for i,j in Q:
        if (i,j) in E:
            assert inpoly(qmark[i,j],K[i],True) and inpoly(qmark[i,j],K[j],True)
        else:
            d=sub(pp[j],pp[i])
            assert max(dot(v,d) for v in K[i])<min(dot(v,d) for v in K[j])
    exits={}
    for i in range(n):
        c=qholes[cells[i]]
        assert inpoly(c,K[i],True)
        delta=w*F(i+1,2*(n+1))
        anchor=add(c,(delta,w));start=add(c,(delta,2*w))
        assert start not in exits;exits[start]=i
        obs=[q for q in chosen if inpoly(q,K[i],True)]
        for e,q in qmark.items():
            if i not in e:continue
            port=add(q,(F(0),2*w))
            chain=[anchor]+detour(start,port,obs,2*w)+[q]
            assert all(inpoly(v,K[i],True) for v in chain)
            for s,t in zip(chain,chain[1:]):
                assert all(clip(s,t,v,w) is None for v in qholes.values())
            assert chain[-1]==q
            routecount+=1
    edges_checked+=len(E)
    graphs+=1
print(f'{graphs} exact disk models; {edges_checked} edge marks and {routecount} rational obstacle-avoiding routes verified')
