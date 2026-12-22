#!/usr/bin/env python3
"""Exact lower bound for kappa (d=3, n=4, p=1) from the output of gbounds.cpp.
usage: ./gbounds 24 > g24.txt ; python3 kappa.py g24.txt"""
import sys
from fractions import Fraction as Q
PI_LO,PI_HI=Q(314159265,10**8),Q(314159266,10**8)
MLO,MHI=Q(13,720)-PI_HI**2/15015,Q(13,720)-PI_LO**2/15015
E={};V={}
for L in open(sys.argv[1]):
    ray,m,Y1,Y2,Y3,nl,dl,nu,du,sc=map(int,L.split())
    lo=Q(27,64)*Q(nl,dl**3*sc**3); hi=Q(27,64)*Q(nu,du**3*sc**3)
    assert lo<=hi
    (E if ray==0 else V)[Q(m,16)]=(4*lo-5*MHI,4*hi-5*MLO)
print('  r   phi(c+r(e-c)) in            phi(c+r(v-c)) in')
for r in sorted(E): print('%6s  [%.6f,%.6f]   [%.6f,%.6f]'%(r,*map(float,E[r]+V[r])))
l,h=V[Q(1)]; assert l<=Q(27,192)-5*MLO and h>=Q(27,192)-5*MHI     # exact value g(v)=27/768
br=sorted(set(x for t in (E,V) for lh in t.values() for x in lh))
kap=Q(0)
for a,b in zip(br,br[1:]):      # a<s<b
    Re=max([r for r,(l,h) in E.items() if h<=a],default=Q(0)); Rv=max([r for r,(l,h) in V.items() if h<=a],default=Q(0))
    lam=min([r for r,(l,h) in E.items() if l>=b],default=Q(1))
    kap+=(b-a)*Re*Rv*(1-lam)
print('kappa >=',float(kap))
print('kappa > 1/200:',kap>Q(1,200),'  kappa > 1/400:',kap>Q(1,400))
C=2*(Q(27,192)-5*MLO)+2*(Q(9,256)+MHI)+Q(3,2)
print('C <=',float(C),'  C < 7/4:',C<Q(7,4),'  kappa/C >=',float(kap/C))
