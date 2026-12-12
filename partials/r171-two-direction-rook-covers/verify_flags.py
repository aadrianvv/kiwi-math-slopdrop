"""Exact check of a six-vertex inequality for oriented rook lines."""
from pathlib import Path
from itertools import product
import json
if not __debug__: raise RuntimeError("Run without -O")

M=100000
lambdas,vectors=json.loads(Path(__file__).with_name('cert.json').read_text())
assert len(lambdas)==243 and all(type(x)==int and abs(x)<=M for x in lambdas)
gram=[[[0]*s for _ in range(s)] for s in (9,9,9,27,27)]
for k,u in vectors:
    assert type(k)==int and 0<=k<5 and len(u)==len(gram[k])
    assert all(type(x)==int for x in u)
    for i,x in enumerate(u):
        for j,y in enumerate(u):
            gram[k][i][j]+=x*y

# An array on each of the cyclic pairs AB, BC, CA has entries indexed 2*i+j.
def score(A,B,C):
    a,b,c=A[0],B[0],C[0]
    t=a+3*b+9*c
    u=int(A[1]==1)
    v=int(C[2]==2)
    s=3*M*(M*(u+v)+lambdas[t+27*A[2]+81*C[1]]*(u-v))
    s-=2*gram[a][b+3*c][B[1]+3*C[2]]
    s-=2*gram[3][t][A[1]+3*B[3]+9*C[2]]
    s-=2*gram[4][t][A[3]+3*B[3]+9*C[3]]
    return s

flips=list(product(range(2),repeat=3))
indices=list(product(range(2),repeat=2))
def relabel(F,x,y):
    return tuple(F[2*(i^x)+(j^y)] for i,j in indices)
def reverse(F):
    return tuple((-F[2*j+i])%3 for i,j in indices)
def orbit(A,B,C):
    for i,j,k in flips:
        a,b,c=relabel(A,i,j),relabel(B,j,k),relabel(C,k,i)
        for _ in range(3):
            yield a,b,c
            yield reverse(c),reverse(b),reverse(a)
            a,b,c=b,c,a

seen=set()
least=None
for A,B,C in product(product(range(3),repeat=4),repeat=3):
    if (A,B,C) in seen:
        continue
    if any(A[2*i+j]==B[2*j+k]==C[2*k+i]==0 for i,j,k in flips):
        continue
    states=list(orbit(A,B,C))
    seen.update(states)
    val=sum(score(*t) for t in states)
    if least is None or val<least:
        least=val

from fractions import Fraction
bound=Fraction(least,2*M**2*48)
print(len(seen),bound,float(bound))
assert len(seen)==405264
assert bound==Fraction(13377118233,20000000000)
