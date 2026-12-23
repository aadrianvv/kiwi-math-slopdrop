#!/usr/bin/env python3
"""Lemma 10 with the offsets theta_m = m radians, in ball arithmetic (python-flint arb, 200 bits): for n=2..nmax the
values f_{m,i}(gamma(t_{m',l})) at all foreign nodes are certified > 0, f_m W_m = id, sum_i f_{m,i} = 1 and the coefficient
norm <= 1 are confirmed to 1e-50.  usage: lemma10_arb.py nmax"""
import sys
from flint import arb, ctx
ctx.prec=200; nmax=int(sys.argv[1]); tiny=arb("1e-50"); lo=None
node=lambda m,i: arb(m)+2*arb.pi()*i/m
for n in range(2,nmax+1):
    D=2*(n-1); g={(m,i):[f(j*node(m,i)) for j in range(1,n) for f in (arb.cos,arb.sin)] for m in range(2,n+1) for i in range(1,m+1)}
    mn=None
    for m in range(2,n+1):
        co={i:[(arb(2)/m)*(1-arb(j//2+1)/m)*x if j//2+1<m else arb(0) for j,x in enumerate(g[m,i])] for i in range(1,m+1)}
        for j in range(D): assert abs(sum((co[i][j] for i in co),arb(0)))<tiny
        for i in co:
            assert sum((x*x for x in co[i]),arb(0))<1+tiny
            for (m2,l),p in g.items():
                v=arb(1)/m+sum((x*y for x,y in zip(co[i],p)),arb(0))
                if m2==m: assert abs(v-(i==l))<tiny
                else:
                    assert v>0
                    if mn is None or v<mn: mn=v
    print(f"n={n}: ok; least foreign value",mn.str(5) if mn is not None else "- (only m=2)")
