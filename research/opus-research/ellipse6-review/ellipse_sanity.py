#!/usr/bin/env python3
"""Floating-point sanity test of Lemma 2 (not a proof): build the actual ellipses for
random certificate lines, take their support functions from the matrix square root,
and compare the hull closure (by dense sampling) with the exact family.
usage: ellipse_sanity.py CERT check.out [count]"""
import sys, random
import numpy as np
from exactcheck import parse
L = open(sys.argv[1]).read().split('\n')
R = [l.split() for l in open(sys.argv[2])]
R = [r for r in R if r[1] != 'BAD' and len(r) == 3][:-1]
random.seed(2)
th = 2*np.pi*(np.arange(40000)+.31)/40000
U = np.stack([np.cos(th), np.sin(th)])
ok = bad = 0
for r in random.sample(R, int(sys.argv[3]) if len(sys.argv) > 3 else 200):
    _, cs = parse(L[int(r[0])])
    M = max(abs(x) for c in cs for x in c)
    for eps in (1e-3/M, 1e-5/M):
        H = []
        for c0, c1, c2, c3, c4 in cs:
            Q = (1+2*eps*c0)*np.eye(2) + 2*eps*np.array([[c3, c4], [c4, -c3]])
            w, V = np.linalg.eigh(Q)
            S = V @ np.diag(np.sqrt(w)) @ V.T
            H.append(eps*(c1*U[0]+c2*U[1]) + np.linalg.norm(S @ U, axis=0))
        o = np.unique(np.argsort(np.array(H), axis=0).T, axis=0)
        fam = {0, 63}
        for q in o:
            s = 0
            for x in q:
                s |= 1 << int(x); fam.add(s)
        while True:
            n = {a & b for a in fam for b in fam} - fam
            if not n: break
            fam |= n
        m = sum(1 << s for s in fam)
        if m == int(r[1]): break
    if m == int(r[1]): ok += 1
    else: bad += 1; print('line', r[0], 'differs at both eps')
print('ellipse families equal to the exact family:', ok, 'not equal:', bad)
