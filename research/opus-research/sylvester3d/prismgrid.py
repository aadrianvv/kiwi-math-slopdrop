#!/usr/bin/env python3
"""Exploration: S/S(tet) for truncated tetrahedra conv(A,B,C, aA, bB, cC) (apex O=0), i.e. all combinatorial prisms."""
import numpy as np, ascent
from ascent import S,MT
ascent.rng=np.random.default_rng(7)
I=np.eye(3);g=[.1,.3,.5,.7,.9];best=[]
for i,a in enumerate(g):
    for b in g[i:]:
        for c in [x for x in g if x>=b]+[1.0]:
            m,e=S(np.vstack([I,I*np.array([a,b,c])[:,None]]),1000000);vol=1-a*b*c
            best.append((m/MT,e/MT,a,b,c,(1-m/MT)/(1-vol)))
best.sort(reverse=True)
print('ratio, stderr, a,b,c, relative loss/cut volume')
for r in best: print('%.4f %.4f  %.1f %.1f %.1f  %.2f'%r)
