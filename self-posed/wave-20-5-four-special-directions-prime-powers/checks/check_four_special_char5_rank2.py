#!/usr/bin/env python3
"""Exhaust char-5 nondegenerate rank-two quadratic quotient Booleanity."""
from itertools import product
p=5
V=list(product(range(p),repeat=2))
def qf(b,v):
    a,c,d=b
    x,y=v
    return (a*x*x+2*c*x*y+d*y*y)%p
def det(m):
    a,b,c,d=m
    return (a*d-b*c)%p
def form(m,r):
    a,b,c,d=m
    assert (b-r*c)%p==0
    return a%p,b%p,(r*d)%p
def mod(v):
    return tuple(t%p for t in v)
hosts=tuples=0
for r in (1,2):
    Q=(1,0,r)
    for a,c,d in product(range(p),repeat=3):
        M=(a,r*c,c,d)
        if not det(M) or not det((a-1,r*c,c,d-1)):continue
        sq=(a*a+r*c*c,r*c*(a+d),c*(a+d),r*c*c+d*d)
        B=form(M,r); C=form(sq,r)
        forms=[mod(u-v for u,v in zip(B,Q)),mod(u-v for u,v in zip(B,C)),mod(-x for x in B),Q]
        tables=[[[(qf(f,v)+e)%p for v in V] for e in range(p)] for f in forms]
        sig=[[(25*sum(t*t for t in row)-sum(row)**2) for row in fs] for fs in tables]
        hosts+=1
        K=[]
        for i,(x,y) in enumerate(V):
            for j,(u,v) in enumerate(V):
                K.append((i,j,((x+u)%5)*5+(y+v)%5,((x+a*u+r*c*v)%5)*5+(y+c*u+d*v)%5))
        for cs in product(range(p),repeat=4):
            # Sum of variances of the four digit profiles divided by 5 is <=1/4.
            if 4*sum(s[e] for s,e in zip(sig,cs))>15625:continue
            tuples+=1
            g=[t[e] for t,e in zip(tables,cs)]
            v0=sum(g[i][0] for i in range(4))
            vals=set()
            for i,j,k,l in K:
                val=g[0][i]+g[1][j]+g[2][k]+g[3][l]
                vals.add(val)
                if len(vals)>2:break
            if len(vals)==2 and max(vals)-min(vals)==5:
                print('FOUND:',r,M,cs,vals,flush=True)
                raise SystemExit(2)
print(f'PASS: no Boolean quotient in {hosts} normalized hosts and {tuples} variance-compatible constant tuples')

from fractions import Fraction
def var(seq):
    return Fraction(len(seq)*sum(t*t for t in seq)-sum(seq)**2,len(seq)**2*25)
for rank,known in [(1,Fraction(4,125)),(2,Fraction(36,625)),(3,Fraction(44,625))]:
    vs=list(product(range(5),repeat=rank))
    v=min(var([(sum(z*z for z in vec[:-1])+a*vec[-1]**2+c)%5 for vec in vs])
          for a,c in product([1,2],range(5)))
    assert v==known
assert hosts==160 and tuples==2544
print('PASS: exact characteristic-5 variance minima in ranks 1–3')
