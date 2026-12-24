#!/usr/bin/env python3
"""Independent integer Bernstein numerator certificate, no SymPy or FFT.
Input: proposed exact symmetric q polynomial list [i,j,num,den], r=1-3e2,t=27e3.
Checks q > 1/6 on all three dyadic rectangles by homogeneous coefficients.
The intrinsic q identity remains a separate proof obligation.
"""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import json, sys

def add(a,b):
 c=a.copy()
 for ij,x in b.items(): c[ij]=c.get(ij,0)+x
 return {ij:x for ij,x in c.items() if x}
def times(a,b):
 c={}
 for (i,j),x in a.items():
  for (k,l),y in b.items(): c[i+k,j+l]=c.get((i+k,j+l),0)+x*y
 return {ij:x for ij,x in c.items() if x}
def scale(a,s):return {ij:x*s for ij,x in a.items() if x*s}
def powers(a,k):
 p=[{(0,0):1}]
 for _ in range(k): p.append(times(p[-1],a))
 return p

def xyz(u,v):return (1-u/2-Q(2,3)*(1-u)*v,u/2+Q(1,3)*(1-u)*v,Q(1,3)*(1-u)*v)

def check(coeff, box):
 u0,u1,v0,v1=box
 d=24
 L={(i,j):1 for i in (0,1) for j in (0,1)}
 X,Y,Z=[{} for _ in range(3)]
 for i,u in enumerate([u0,u1]):
  for j,v in enumerate([v0,v1]):
   for P,x in zip([X,Y,Z],xyz(u,v)):
    a=d*x
    assert a.denominator==1
    P[i,j]=int(a)
 assert add(add(X,Y),Z)==scale(L,d)
 # Basis polynomial multiplied by d^degree * L^degree; r denominator has extra 2.
 R=add(scale(add(add(times(X,X),times(Y,Y)),times(Z,Z)),3),scale(times(L,L),-d*d))
 T=scale(times(times(X,Y),Z),27)
 LP=powers(L,24); RP=powers(R,12); TP=powers(T,8)
 den=lcm(6,*(b*(2**i)*(d**(2*i+3*j)) for i,j,a,b in coeff))
 P=scale(LP[24],-den//6)
 for i,j,a,b in coeff:
  d0=b*2**i*d**(2*i+3*j)
  assert den%d0==0 and 2*i+3*j<=24
  P=add(P,scale(times(times(RP[i],TP[j]),LP[24-2*i-3*j]),a*(den//d0)))
 assert set(P)=={(i,j) for i in range(25) for j in range(25)}
 assert all(v>0 for v in P.values())
 return {'den':str(den),'min':str(min(P.values())),'rows':[[str(P[i,j]) for j in range(25)] for i in range(25)]}

src=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('S0002-q-polynomial.json')
C=[(i,j,int(a),int(b)) for i,j,a,b in json.loads(src.read_text())]
boxes=[(Q(0),Q(1,2),Q(0),Q(1,2)),(Q(0),Q(1,2),Q(1,2),Q(1)),(Q(1,2),Q(1),Q(0),Q(1))]
result=[check(C,b) for b in boxes]
for i,r in enumerate(result): print(f'box {i}: all 625 numerator coefficients strictly positive; min={r["min"]}; denominator={r["den"]}')
if len(sys.argv)>2:Path(sys.argv[2]).write_text(json.dumps(result,indent=2)+'\n')
