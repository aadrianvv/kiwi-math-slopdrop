#!/usr/bin/env python3
"""Exact lower bound for kappa = E[N phi]/E[N] (d=3, n=4, p=1); see PROOF.md, Section 6.
usage: python3 kappa.py points > points.txt ; ./gbounds 24 < points.txt > g24.txt ; python3 kappa.py g24.txt"""
import sys
from fractions import Fraction as Q
from math import lcm
q=6                                                    # the chamber (c,e,v) is cut into q^2 triangles
c,e,v=(Q(1,3),)*3,(Q(1,2),Q(1,2),Q(0)),(Q(1),Q(0),Q(0))
def P(a,b): return tuple(((q-a-b)*x+a*y+b*z)/q for x,y,z in zip(c,e,v))   # N(P(a,b))=(a+b)/q
cells=[((a,b),(a+1,b),(a,b+1)) for a in range(q) for b in range(q-a)]+[((a+1,b),(a,b+1),(a+1,b+1)) for a in range(q-1) for b in range(q-1-a)]
assert len(cells)==q*q
def cell(t):                                           # (mean of N on the cell, N-weighted centroid)
    n=[Q(a+b,q) for a,b in t]; s=sum(n); p=[P(a,b) for a,b in t]
    return s/3,tuple(sum((s+ni)*pi[k] for ni,pi in zip(n,p))/(4*s) for k in range(3))
C=[cell(t) for t in cells]
if sys.argv[1]=='points':
    for _,y in C:
        D=lcm(*(x.denominator for x in y)); print(*(int(x*D) for x in y),D)
    for y in (c,e,v): print(*(int(x*6) for x in y),6)
    sys.exit()
PI_LO,PI_HI=Q(314159265,10**8),Q(314159266,10**8)
MLO,MHI=Q(13,720)-PI_HI**2/15015,Q(13,720)-PI_LO**2/15015
phi={}
for L in open(sys.argv[1]):
    Y1,Y2,Y3,D,nl,dl,nu,du,sc=map(int,L.split())
    lo=Q(27,64)*Q(nl,dl**3*sc**3); hi=Q(27,64)*Q(nu,du**3*sc**3); assert lo<=hi
    phi[(Q(Y1,D),Q(Y2,D),Q(Y3,D))]=(4*lo-5*MHI,4*hi-5*MLO)
for n,y in zip(('centre','edge midpoint','vertex'),(c,e,v)): print('phi(%s) in [%.6f, %.6f]'%(n,*map(float,phi[y])))
l,h=phi[v]; assert l<=Q(27,192)-5*MLO and h>=Q(27,192)-5*MHI          # exact value: g(v)=27/768
kap=sum(m*phi[y][0] for m,y in C)/(q*q)/Q(2,3)
Cst=2*(Q(27,192)-5*MLO)+2*(Q(9,256)+MHI)+3*(Q(1,2)-10*MLO*(1-Q(3,400)))      # valid for eps<=1/400
print('kappa >= %.6f ; kappa > 43/10000: %s'%(kap,kap>Q(43,10000)))
print('C <= %.6f ; C < 6/5: %s'%(Cst,Cst<Q(6,5)))
