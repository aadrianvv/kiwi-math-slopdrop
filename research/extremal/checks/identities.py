"""Exact algebra checks for the coplanar-points drafts. Requires SymPy."""

import sympy as sp

x, y, z, s, a, b, c, d, h = sp.symbols("x y z s a b c d h")
B = sp.Matrix([[b, 0, 0], [0, a, d], [0, d, c]])
C = sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]])
assert sp.expand((C - s * B).det() + s * b * (s**2 * a * c - (1 - s * d)**2)) == 0
L = sp.Matrix([[1, 0], [0, 1], [a, b]])
assert L.T * C * L == sp.Matrix([[0, a], [a, 2 * b]])
assert sp.Matrix([[x, 0, d], [0, 0, c], [d, c, h]]).det() == -c**2 * x

# Six distinct sample nodes, with a seventh off the conic.
def evaluation(points):
    return sp.Matrix([[1, u, v, u*u, u*v, v*v, w] for u, v, w in points])


nodes = list(map(sp.Integer, [-9, -3, -1, 2, 4, 5]))
for kind in ("circle", "hyperbola", "parabola"):
    if kind == "circle":
        rows = [(sp.cos(j * sp.pi / 3), sp.sin(j * sp.pi / 3), (-1)**j)
                for j in range(6)] + [(0, 0, 0)]
    elif kind == "hyperbola":
        rows = [(u, 1/u, u**3) for u in nodes] + [(0, 0, 0)]
    else:
        rows = [(u, u**2, u**5) for u in nodes] + [(0, 1, 0)]
    M = evaluation(rows)
    assert M.det() != 0
    data = sp.Matrix([a * u**3 + b * v**3 + c * u*v**2 for u, v, _ in rows])
    residual = sp.expand((M.inv() * data)[6])
    if kind == "circle":
        assert residual == (a - c) / 4
    elif kind == "hyperbola":
        assert residual == a - b/sp.prod(nodes)
    else:
        assert residual == b*sum(nodes) + c
    print(kind, "extra coefficient", residual)

# Section 5. The remaining free derivatives cancel from the normalized jets.
g, r = sp.symbols("g r")
assert sp.solve([g/2 - h + 2*r, g + h + r], [g, r]) == {g: -2*h, r: h}
P = y**2/2 - x**2*y + x**4/4
Q = -x*y**2/2 + x**5/20
f = P + y - sp.Rational(1, 100)
jac = sp.diff(f, x)*sp.diff(Q, y) - sp.diff(f, y)*sp.diff(Q, x)
# On Q = 0 away from x = 0 we have y² = x⁴ / 10.
branch = (x**4/20 + x**4/4 - sp.Rational(1, 100))**2 - (1-x**2)**2*x**4/10
assert sp.Poly(branch, x).count_roots(-sp.oo, sp.oo) == 6
assert sp.gcd(branch, sp.diff(branch, x)) == 1
assert branch.subs(x, 0) != 0 and branch.subs(x, 1) != 0
along = (sp.Rational(1, 100) - 3*x**4/10) / (1-x**2)
assert sp.gcd(sp.together(jac.subs(y, along)).as_numer_denom()[0], branch) == 1
print("Triple-root limit has six transverse solutions with nonzero x")

# Dimension four. Iterate the implicit equation in the truncated power series ring.
U, V = x**2 - y**2 - 2*x*y*(x**2+y**2), 2*x*y + x**4 - y**4
Y = 0
for _ in range(4):
    Y = sp.series((a*U+b*V).subs(y, Y), x, 0, 5).removeO()
res = sp.series((c*U+d*V).subs(y, Y), x, 0, 5).removeO().expand()
assert res.coeff(x, 2) == c
assert res.subs(c, 0).coeff(x, 3) == 2*a*d
assert res.subs({c: 0, a: 0}) == d*x**4
print("One-direction limit", res)
