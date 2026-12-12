"""Replay for Wave 60.3: the overlap counts I_ab, D, W used in the proof, and the
algebra that turns the bracket into g(u)+g(v).

1. On several N x M grids, count by brute force
   - I_ab: ordered pairs of intersecting directed arcs of types a, b (repeats included);
   - D: ordered pairs of atoms (source arc -> target arc of the same type) whose source
     arcs or whose target arcs intersect;
   - W: ordered pairs of distinct compatible atoms whose source arcs intersect;
   and compare with n(5u-2), n(5v-2), 4nuv, D = 2B - sum I_ab^2 and
   W = 2n^2((2u-1)^2+(2v-1)^2+4u^2v^2).
2. Symbolically, n * [ (2 lam^2 - lam)/n + lam/n - B/n^4 + W/(2n^3) ] = g(u)+g(v).
3. Square case: 2 g(1-1/s)/s^2 = -2/s^3 + O(s^-4) and mu = 2(s-1)/(s+1).
Exact integer/rational arithmetic throughout. Requires sympy.
"""
import itertools
from fractions import Fraction as Q
import sympy as sp

def arcs(N, M):
    H = [((a, b), (a, b + 1)) for a in range(N) for b in range(M - 1)]
    V = [((a, b), (a + 1, b)) for a in range(N - 1) for b in range(M)]
    return {'H': H, 'V': V}

for N, M in [(2, 2), (2, 5), (3, 4), (4, 4), (5, 7)]:
    n = N * M; u = Q(M - 1, M); v = Q(N - 1, N)
    T = arcs(N, M)
    I = {a + b: sum(1 for e in T[a] for f in T[b] if set(e) & set(f)) for a in 'HV' for b in 'HV'}
    assert I['HH'] == n * (5 * u - 2) and I['VV'] == n * (5 * v - 2)
    assert I['HV'] == I['VH'] == 4 * n * u * v
    atoms = [(s, t) for ty in 'HV' for s in T[ty] for t in T[ty]]
    D = W = 0
    for (s1, t1), (s2, t2) in itertools.product(atoms, repeat=2):
        si = bool(set(s1) & set(s2)); ti = bool(set(t1) & set(t2))
        D += si or ti
        if (s1, t1) != (s2, t2) and si:
            m = {}; ok = True
            for x, y in list(zip(s1, t1)) + list(zip(s2, t2)):
                ok &= m.get(x, y) == y; m[x] = y
            W += ok and len(set(m.values())) == len(m)
    mH, mV = n * u, n * v
    B = I['HH'] * mH ** 2 + I['VV'] * mV ** 2 + 2 * I['HV'] * mH * mV
    assert D == 2 * B - sum(x * x for x in I.values())
    assert W == 2 * n * n * ((2 * u - 1) ** 2 + (2 * v - 1) ** 2 + 4 * u * u * v * v)
    print(f'{N}x{M}: I_HH={I["HH"]} I_VV={I["VV"]} I_HV={I["HV"]} D={D} W={W}  (all match)')

u, v, n, s = sp.symbols('u v n s', positive=True)
lam = u**2 + v**2
B = (n*(5*u - 2))*(n*u)**2 + (n*(5*v - 2))*(n*v)**2 + 2*(4*n*u*v)*(n*u)*(n*v)
W = 2*n**2*((2*u - 1)**2 + (2*v - 1)**2 + 4*u**2*v**2)
g = lambda z: (z - 1)*(2*z - 1)*(z**2 - z + 1)
first = sp.expand(n*((2*lam**2 - lam)/n + lam/n - B/n**4 + W/(2*n**3)))
assert sp.simplify(first - (g(u) + g(v))) == 0
print('first-order coefficient equals g(u)+g(v)')
sq = sp.series(2*g(1 - 1/s)/s**2, s, sp.oo, 5)
print('square case 2g(1-1/s)/s^2 =', sq)
mu = sp.simplify(s**2*2*(1 - 1/s)**2/(s**2 - 1))
assert sp.simplify(mu - 2*(s - 1)/(s + 1)) == 0
print('mu(s,s) = 2(s-1)/(s+1)')
