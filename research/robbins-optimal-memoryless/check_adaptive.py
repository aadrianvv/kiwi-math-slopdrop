#!/usr/bin/env python3
"""An adaptive Poisson stopping rule and a one-sided integer certificate."""
from fractions import Fraction as F

M,T = 12,40
r,a = F(16,15),F(61,50)
h,m = 1-1/r,(1+1/r)/2
y = [a*r**j for j in range(M+1)]
dy = [v-u for u,v in zip(y,y[1:])]
md = [(u+v)/2 for u,v in zip(y,y[1:])]
Y = y[-1]
assert a<2<Y and y[1]<2

def K(x):
    return 1-x/3 if x<=2 else 4/(3*x*x)

def IK(x):
    return x-x*x/6 if x<=2 else 2-4/(3*x)

def actions(i):
    # Integer policy table. Each incremental cost is affine in the occupancy bits.
    H = r**i-1
    low = m*max(0,a-2/r**i)**2*r**i/6
    x = [z*m for z in md]
    cnt = [1+H*dz/2 for dz in dy]
    scale = 2**60
    def coeff(j,k):
        if k<0:
            return x[j]-F(4,3)-K(x[j])-H*4/(3*Y)+low
        return cnt[k]*(F(int(k<j))+F(int(k==j),2)-K(x[k]))
    tab = [[int(scale*dy[j]*coeff(j,k)//1) for k in range(-1,M)] for j in range(M)]
    cur=[row[0] for row in tab]
    result=[0]*(1<<M)
    # Gray-code enumeration to update all 12 increments at once.
    last=0
    for z in range(1<<M):
        mask=z^(z>>1)
        if z:
            p=(last^mask).bit_length()
            sign=1 if mask>last else -1
            cur=[u+sign*w[p] for u,w in zip(cur,tab)]
        total=best=act=0
        for j,cost in enumerate(cur):
            total+=cost
            if total<best:best,act=total,j+1
        result[mask]=act
        last=mask
    return result

W=10**24
def up(x):
    assert x>=0
    return -((-x*W)//1)

def mul(x,y):
    return (x*y+W-1)//W

def scale(row,q):
    return [mul(v,q) for v in row]

def merge(D,k,row):
    if k not in D:D[k]=row
    else:
        z=D[k];D[k]=[p+q for p,q in zip(z,row)]

def exp_bounds(x):
    # Upward bounds on exp(-x) and 1-exp(-x), alternating Taylor at x/8.
    assert 0<=x<=4
    b=s=F(1)
    for k in range(1,21):
        b*=-x/(8*k);s+=b
    return up(s**8),up(1-(s-b)**8)

def poisson(D,j,rate):
    # Arrivals in an untested bin. Active vector order: mass, low count,
    # low deficit from a, then unconditional active-bin count moments.
    bit=1<<j
    p,q=exp_bounds(rate)
    v=up(rate)
    out={}
    for mask,row in D.items():
        increment=mul(v,row[0])
        if mask&bit:
            occupied=row.copy()
        else:
            merge(out,mask,scale(row,p))
            occupied=scale(row,q)
        occupied[3+j]+=increment
        merge(out,mask|bit,occupied)
    return out

R=0
D={0:[W]+[0]*(2+M)}
change=[up(z) for z in [a*h,1/r,a-md[0]/r]]
for i in range(T):
    policy=actions(i)
    groups=[{} for _ in y]
    for mask,row in D.items():groups[policy[mask]][mask]=row
    DD={}
    for l,P in enumerate(groups):
        if not P:continue
        L=y[l]
        p,q=exp_bounds(L*h)
        # Cost before survival and the surviving weighted law.
        first=up(((1+L)*q+h*L*p)/(2*W))
        vec=[first,up((L-a)*q/(W*L)),up(q/(W*L))]
        vec.extend(up((L-t)*q/(W*L)) for t in md[:l])
        Q={}
        for mask,row in P.items():
            R+=sum(mul(x,c) for x,c in zip(row,vec))
            Q[mask]=scale(row,p)
        for j in range(l,M):Q=poisson(Q,j,h*dy[j])
        for mask,row in Q.items():
            newlow=sum(mul(x,c) for x,c in zip(row[1:4],change))
            merge(DD,mask>>1,[row[0],row[1]+row[3],newlow]+row[4:]+[0])
    D=poisson(DD,M-1,(r**(i+1)-1)*dy[-1])

tail=[up(F(7,3)+(r**T-1)*4/(3*Y)),up(1-a/3),up(F(1,3))]
tail.extend(up((IK(v)-IK(u))/(v-u)) for u,v in zip(y,y[1:]))
R+=sum(sum(mul(x,c) for x,c in zip(row,tail)) for row in D.values())
print('adaptive cost upper bound',R,'/',W)
assert R*100000<231651*W

