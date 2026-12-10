"""Exact small-level regression of the Schur/graph indexing; not the proof."""
import sympy as sp

x = sp.symbols("x")
q, y, d = (sp.Poly(p, x, domain=sp.ZZ) for p in (1, x, 1))
X = sp.Poly(x, x, domain=sp.ZZ)

for n in range(8):
    numerator = (X*q+y)**2 - 4*d*d
    f = numerator.exquo(4*q)
    if n <= 5:
        matrix = sp.zeros(2**n + 1)
        for j in range(n + 1):
            step = 2**j
            for u in range(0, 2**n, step):
                matrix[u, u+step] = matrix[u+step, u] = 1
        direct = sp.Poly(matrix.charpoly(x).as_expr(), x, domain=sp.ZZ)
        assert f == direct, (n, f, direct)
    gcd = f.gcd(f.diff())
    assert gcd == sp.Poly(x + 1 if n == 1 else 1, x, domain=sp.ZZ), (n, gcd)
    print(f"n={n}: degree {f.degree()}, repeated-factor gcd {gcd.as_expr()}")
    q, y, d = q*y, y*y - 2*d*d, q*y + d*d
