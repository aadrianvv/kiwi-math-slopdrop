#!/usr/bin/env python3
"""SANITY-ONLY (verification campaign, 2026-12): algebra behind the parity-weighted bound (1).

Checks, symbolically in q (sympy) and numerically for small even q:
  * 2*[C(n-D,2) - (n-1)C(q-1,2) - (q-1)(q^2+2-D)] == g(D)   (maximum-degree cutoff),
  * g(q+3) = 4-2q and g(q^2+q) = -q^4+2q^3+3q^2-8q+4, and g < 0 on [q+3, q^2+q] for q in {4,...,128} even,
  * 2B = (q+2)n - 2(q+1) and 2B - (n-1) = q^3 + 2q^2  (so failure of (1) forces e >= (q^3+2q^2)/2 + 1),
  * C(n,2) - B = q^2(q^2+q-1)/2, hence B == C(n,2) (mod 4) iff 4 | q, and the packing minimum.
"""
from sympy import symbols, expand

q, D = symbols("q D")
n = q**2 + q + 1
g = D**2 - (2 * q**2 + 3) * D + 2 * q**3 + 5 * q**2 - 5 * q + 4
lhs = (n - D) * (n - D - 1) - (n - 1) * (q - 1) * (q - 2) - 2 * (q - 1) * (q**2 + 2 - D)
assert expand(lhs - g) == 0
assert expand(g.subs(D, q + 3) - (4 - 2 * q)) == 0
assert expand(g.subs(D, q**2 + q) - (-q**4 + 2 * q**3 + 3 * q**2 - 8 * q + 4)) == 0
B = (q * (q + 1) ** 2 + q**2) / 2
assert expand(2 * B - ((q + 2) * n - 2 * (q + 1))) == 0
assert expand(2 * B - (n - 1) - (q**3 + 2 * q**2)) == 0
assert expand(n * (n - 1) / 2 - B - q**2 * (q**2 + q - 1) / 2) == 0
print("symbolic identities: OK")
for qq in range(4, 129, 2):
    nn = qq * qq + qq + 1
    gg = lambda d: d * d - (2 * qq * qq + 3) * d + 2 * qq**3 + 5 * qq * qq - 5 * qq + 4
    assert all(gg(d) < 0 for d in range(qq + 3, nn)), qq
    Bq = (qq * (qq + 1) ** 2 + qq * qq) // 2
    r = (nn * (nn - 1) // 2 - Bq) % 4
    assert (r == 0) == (qq % 4 == 0), qq
print("g(D) < 0 on [q+3, q^2+q] for even 4 <= q <= 128; residue condition 4 | q: OK")
for qq in (4, 8, 16, 32, 64):
    nn = qq * qq + qq + 1
    Bq = (qq * (qq + 1) ** 2 + qq * qq) // 2
    print(f"q={qq}: n={nn}, B={Bq}, (C(n,2)-B)/4={(nn*(nn-1)//2-Bq)//4} = q^2(q^2+q-1)/8={qq*qq*(qq*qq+qq-1)//8}")
