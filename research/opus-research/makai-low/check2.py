#!/usr/bin/env python3
"""Second check of PROOF.md, written separately from verify_strict.py. It parses the tables of PROOF.md and ../makai/PROOF.md.
Run: python3 check2.py   (standard library, exact integers/rationals)"""
import re, os
from fractions import Fraction as R
from math import factorial
here = os.path.dirname(os.path.abspath(__file__))
def ints(s): return [tuple(int(x) for x in re.sub(r'[−–]', '-', m).split(',')) for m in re.findall(r'\(([^()]*,[^()]*)\)', s)]
def ip(a, b): return sum(x*y for x, y in zip(a, b))
old = open(os.path.join(here, '..', 'makai', 'PROOF.md'), encoding='utf-8').read().split('\n')
new = open(os.path.join(here, 'PROOF.md'), encoding='utf-8').read().split('\n')

p, V, f = {}, {}, {}
for L in old:
    c = [x.strip() for x in L.strip().strip('|').split('|')]
    if len(c) == 4 and c[0].isdigit() and len(c[0]) == 1: t = ints(c[1]+c[2]); p[int(c[0])] = t[0]; V[int(c[0])] = t[1:]
    if len(c) == 3 and re.fullmatch(r'\d\d', c[0]): f[int(c[0][0]), int(c[0][1])] = ints(c[1])[0]
assert len(p) == 7 and len(f) == 21 and [len(V[i]) for i in range(7)] == [2, 2, 1, 1, 1, 1, 0]
v, w, g, P, D, H = {}, {}, {}, {}, {}, {}
for L in new:
    c = [x.strip() for x in L.strip().strip('|').split('|')]
    if len(c) == 4 and re.fullmatch(r'\d', c[0]):
        i = int(c[0]); g[i] = ints(c[3])[0]
        if i < 6: v[i] = ints(c[1])[0]; w[i] = ints(c[2])[0]
    if len(c) == 3 and re.fullmatch(r'\d', c[0]): P[int(c[0])], D[int(c[0])] = ints(c[1])[0], ints(c[2])[0]
    if len(c) == 2 and re.fullmatch(r'\d\d', c[0]): H[int(c[0][0]), int(c[0][1])] = ints(c[1])[0]
assert len(g) == 7 and len(w) == 6 and len(P) == len(D) == 8 and len(H) == 28

# base family, conditions (a)-(c), and Lemma 2 at sample parameters
def F(i, j): return f[i, j] if i < j else tuple(-x for x in f[j, i])
for i in range(7):
    for j in range(7):
        if i == j: continue
        z = [ip(F(i, j), p[l]) for l in range(7)]
        assert all(ip(F(i, j), d) == 0 for d in V[i]+V[j]) and all(z[i] < z[l] < z[j] for l in range(7) if l not in (i, j))
        assert ip(g[i], p[j]) > ip(g[i], p[i])
        if i < 6: assert ip(F(i, j), w[i]) > 0
    assert all(ip(g[i], d) == 0 for d in V[i])
    if i < 6: assert ip(g[i], w[i]) == 0 and v[i] in V[i]
def det(M):
    M = [list(map(R, r)) for r in M]; d = R(1)
    for c in range(len(M)):
        k = next((k for k in range(c, len(M)) if M[k][c]), None)
        if k is None: return R(0)
        if k != c: M[c], M[k] = M[k], M[c]; d = -d
        d *= M[c][c]
        for k in range(c+1, len(M)):
            t = M[k][c]/M[c][c]; M[k] = [x-t*y for x, y in zip(M[k], M[c])]
    return d
def curve(i, t): return p[i] if i == 6 else tuple(p[i][c]+t*v[i][c]+t*t*R(w[i][c])/2 for c in range(4))
def space(i, t): return [] if i == 6 else [tuple(v[i][c]+t*w[i][c] for c in range(4))]+[d for d in V[i] if d != v[i]]
T = [R(0), R(1, 10**10), R(3, 10**10), R(1, 10**9)]; n = 0
for i in range(6):
    for j in range(i+1, 7):                       # functional = cofactor vector of the direction vectors, filled up near f_ij
        for a in T:
            for b in T:
                B = space(i, a)+space(j, b); E = []
                for d in B:                       # independent subset (e_4 occurs twice for the pair 01)
                    if d not in E: E.append(d)
                # f - sum c_e e solved from the Gram system (Cramer)
                G = [[ip(x, y) for y in E] for x in E]; r = [ip(x, F(i, j)) for x in E]; dd = det(G) if E else 1
                co = [det([[r[x] if y == k else G[x][y] for y in range(len(E))] for x in range(len(E))])/dd for k in range(len(E))]
                q = tuple(R(F(i, j)[c])-sum(co[k]*E[k][c] for k in range(len(E))) for c in range(4))
                assert all(ip(q, d) == 0 for d in B)
                lo, hi = ip(q, curve(i, a)), ip(q, curve(j, b)); assert lo < hi
                for l in range(7):
                    for t in T:
                        z = ip(q, curve(l, t))
                        assert z >= lo and z <= hi
                        assert (z == lo) == (l == i and (i == 6 or t == a)) and (z == hi) == (l == j and (j == 6 or t == b)); n += 1
print("base family and Lemma 2 at sample parameters: ok (%d values)" % n)

# counts by enumeration of the numbers (n0,n1,n2) of symbols of dimension 0,1,2:  multinomial * 4^n1 * 2^n2
def words(r, a): return sum(factorial(r)//(factorial(r-n1-n2)*factorial(n1)*factorial(n2))*4**n1*2**n2 for n2 in range(a//2+1) for n1 in [a-2*n2] if n1+n2 <= r)
s = sum(2**(a-13)*words(12, a) for a in range(13, 22)); assert s == 69141616640 > 2**36
s = sum(2**a*words(12, a) for a in range(0, 22)); assert s > 2**49
print("counts: ok")

# eight segments in R^4, at all 16 endpoints
rho = R(1, 10**6)
S = [[tuple(map(R, P[i])), tuple(P[i][c]+rho*D[i][c] for c in range(4))] for i in range(8)]
for i in range(8):
    for j in range(i+1, 8):
        lo = {ip(H[i, j], x) for x in S[i]}; hi = {ip(H[i, j], x) for x in S[j]}
        assert len(lo) == len(hi) == 1 and min(lo) < min(hi)
        assert all(min(lo) < ip(H[i, j], x) < min(hi) for l in range(8) if l not in (i, j) for x in S[l])
        assert any(D[i][a]*D[j][b] != D[i][b]*D[j][a] for a in range(4) for b in range(4))
assert any(det([[P[l][c]-P[0][c] for c in range(4)] for l in (1, 2, 3, x)]) != 0 for x in range(4, 8))
print("OK: base data (a)-(c), counts 2^36 and 2^49 exceeded, 8 strictly antipodal segments in R^4 (28 pairs, 16 endpoints)")
