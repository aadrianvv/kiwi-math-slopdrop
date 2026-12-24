#!/usr/bin/env python3
"""Exact arithmetic checks for the quartic calculation. Python 3, no dependencies.
Run without -O. Polynomials below have integer coefficients in (p,q,r,s,t,b,c,h).
"""

from fractions import Fraction
from itertools import product
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Run without -O")

zero = (0,) * 8


def K(n):
    return {zero: n} if n else {}


def add(a, b):
    out = a.copy()
    for u, v in b.items():
        t = out.get(u, 0) + v
        if t:
            out[u] = t
        else:
            out.pop(u, None)
    return out


def scale(n, a):
    return {u: n * v for u, v in a.items()} if n else {}


def mul(a, b):
    out = {}
    for u, x in a.items():
        for v, y in b.items():
            w = tuple(i + j for i, j in zip(u, v))
            t = out.get(w, 0) + x * y
            if t:
                out[w] = t
            else:
                out.pop(w, None)
    return out


def lin(*terms):
    out = {}
    for n, a in terms:
        out = add(out, scale(n, a))
    return out


def mons(d):
    return [(i, j, d-i-j) for i in range(d+1) for j in range(d-i+1)]


M = mons(4)


def matrix(f):
    # f maps exponent triples to coefficients. Form f(BZ-CY,CX-AZ,AY-BX).
    T = [[{} for _ in M] for _ in M]
    for (i, j, k), a in f.items():
        assert i+j+k == 4
        for I, J, L in product(range(i+1), range(j+1), range(k+1)):
            row = M.index((j-J+L, I+k-L, i-I+J))
            col = M.index((J+k-L, i-I+L, I+j-J))
            n = comb(i, I)*comb(j, J)*comb(k, L)*(-1)**(i-I+j-J+k-L)
            T[row][col] = add(T[row][col], scale(n, a))
    assert T == list(map(list, zip(*T)))
    return T


def det(T, rows, cols):
    # Partial Leibniz sums, state = subset of columns used in previous rows.
    D = {0: K(1)}
    for i in rows:
        E = {}
        for mask, v in D.items():
            for j, col in enumerate(cols):
                a = T[i][col]
                if not a or (mask >> j) & 1:
                    continue
                sign = (-1)**bin(mask >> (j+1)).count("1")
                nxt = mask | (1 << j)
                E[nxt] = add(E.get(nxt, {}), scale(sign, mul(v, a)))
        D = {m: v for m, v in E.items() if v}
    return D.get((1 << len(cols))-1, {})


p, q, r, s, t, b, c, h = [{tuple(int(i == j) for j in range(8)): 1}
                            for i in range(8)]
normal = {(3,0,1): K(1), (2,2,0): K(1), (1,2,1): p, (0,4,0): q,
          (1,1,2): r, (0,3,1): s, (1,0,3): t, (0,2,2): b, (0,1,3): c,
          (0,0,4): h}
T = matrix(normal)
H = list(range(9)) + [11]
J = [i for i in range(15) if i not in H]
assert det(T, H, H) == K(-81)
# The dictionary lists 3*R_ij. Check by bordered minors.
three_R = {
    (0, 0): lin((4,p), (18,q)),
    (0, 1): lin((-7,r), (-9,s)),
    (0, 2): lin((-2,mul(p,p)), (2,t), (-2,b)),
    (1, 1): lin((36,t), (12,b)),
    (0, 3): lin((1,mul(p,r)), (3,c)),
    (1, 3): lin((-8,mul(p,t)), (1,mul(r,r)), (-24,h)),
    (0, 4): lin((2,mul(p,b)), (3,mul(q,t)), (-3,mul(q,b)),
                (-3,mul(r,s)), (-2,h)),
}
for (i,j), entry in three_R.items():
    actual = det(T, H+[J[i]], H+[J[j]])
    assert actual == scale(-27, entry), ((i,j), actual)
print("Normal form: leading determinant -81; 7 bordered identities verified")


def val(a, point):
    return sum(c*prod(x**e for x, e in zip(point, u)) for u,c in a.items())


# Resolve linear identities over Q[p,r] and check residual obstruction.
P = p
R = r
sub = [P, scale(Fraction(-2,9),P), R, scale(Fraction(-7,9),R),
       scale(Fraction(1,4),mul(P,P)), scale(Fraction(-3,4),mul(P,P)),
       scale(Fraction(-1,3),mul(P,R)),
       scale(Fraction(1,24),lin((1,mul(R,R)),(-2,mul(P,mul(P,P)))))]
for key, a in three_R.items():
    res = {}
    for exps, coeff in a.items():
        term = K(coeff)
        for x, e in zip(sub, exps):
            for _ in range(e):
                term = mul(term, x)
        res = add(res, term)
    if key != (0,4):
        assert not res
    else:
        obs = lin((8,mul(P,mul(P,P))),(-9,mul(R,R)))
        ratio = res[next(iter(obs))] / obs[next(iter(obs))]
        assert ratio and res == scale(ratio,obs)
        print("Final 3R_04 after substitutions:", ratio, "times 8p^3-9r^2")
pt = [val(a, (2,0,Fraction(8,3),0,0,0,0,0)) for a in sub]
for u,v,w in product(range(5),repeat=3):
    U, V = 3*u-2*v-w, v+w
    F = sum(val(a, pt)*u**i*v**j*w**k for (i,j,k), a in normal.items())
    # Degree <=4 in each variable: the 5^3 grid suffices for an identity.
    assert 27*F == U*(U*U*w+3*U*V*V+12*V**3)
print("Factorization verified on a unisolvent 5^3 grid")


def annihilates(T, operator):
    weights = [operator.get(m,0)*prod(map(factorial,m)) for m in M]
    return all(not lin(*zip(weights, row)) for row in T)


def plus(u,v):
    return tuple(i+j for i,j in zip(u,v))


def prolonged(ops, cubic):
    # Exact row span in degree seven of listed annihilators times S_3.
    pivots = {}

    def reduce(row):
        while row:
            m = min(row)
            if m not in pivots:
                break
            row = add(row,scale(-row[m], pivots[m]))
        return row

    for op in ops:
        for m in mons(3):
            row = reduce({plus(u,m): z for u,z in op.items()})
            if row:
                lead = min(row)
                pivots[lead] = scale(Fraction(1,row[lead]),row)
    for m in M:
        assert not reduce({plus(cubic,m): 1}), (cubic,m)
    return len(pivots)


ann1 = [{(4,0,0):1}, {(3,1,0):1}, {(3,0,1):1}]
ann2 = [{(0,4,0):1}, {(2,2,0):1}, {(3,0,1):2,(0,2,2):3},
        {(3,1,0):1,(0,3,1):-1}]
ann3 = [{(0,0,4):1}, {(2,2,0):1}, {(3,0,1):1,(0,3,1):-1},
        {(3,1,0):4,(0,4,0):1}, {(4,0,0):1,(1,3,0):4}]
cases = [
    ({(2,2,0):1,(1,1,2):2,(0,0,4):1},list(range(15)),-16384,[],None),
    ({(2,1,1):1,(1,2,1):1,(1,1,2):1},[1,2,3,5,6,7,8,9,10,11,12],6,[],None),
    ({(2,1,1):1},[1,2,3,5,6,7,8,9,10,11],-4,ann1,(3,0,0)),
    ({(3,0,1):1,(0,3,1):1},list(range(1,11)),-729,ann3,(2,1,0)),
    ({(3,1,0):1,(0,3,1):1},[0,1,2,3,5,6,7,8,9,10],-729,ann2,(0,3,0)),
    ({(3,0,1):1,(2,2,0):1},H,-81,ann1,(3,0,0)),
]
for k,(f,rows,expected,ops,cubic) in enumerate(cases,1):
    T = matrix({exp:K(a) for exp,a in f.items()})
    assert det(T,rows,rows) == K(expected)
    assert all(annihilates(T, op) for op in ops)
    print("Case", k, "det", expected, "operators verified", len(ops))
    if cubic:
        n = prolonged(ops,cubic)
        print("  degree-7 rank (listed operators only)", n, "forced cubic", cubic)
