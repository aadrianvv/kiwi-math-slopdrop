"""Checks the numerical inequalities of STATUS.md with ball arithmetic (python-flint).
Every 'assert' compares arb balls, so a pass is a proof of that inequality up to the
correctness of flint.  Run: python verify.py"""
from flint import arb, ctx, fmpq, fmpz_poly, fmpq_poly
ctx.prec = 200
pi = arb.pi(); A = lambda a, b=1: arb(fmpq(a, b))
g = lambda x: arb(x).gamma()
def fact(n): return arb(n + 1).gamma()
def f(d):                       # L_simplex^d
    return fact(d) / (arb(d + 1)**(A(d + 1, 2)) * arb(d + 2)**A(d, 2))
def LB(d):                      # L_ball^d
    return g(A(d, 2) + 1) / (pi * (d + 2))**A(d, 2)
def binom(x, y): return g(x + 1) / (g(y + 1) * g(x - y + 1))
def SB(d):                      # Kingman's S(ball)
    m = d + 1
    return binom(arb(m), A(m, 2))**m / binom(arb(m * m), A(m * m, 2)) / arb(2)**d

mstar = A(13, 720) - pi**2 / 15015
assert (SB(3) - A(9, 715)).overlaps(arb(0)) and abs(SB(3) - A(9, 715)) < A(1, 10**40)
c = mstar / f(3) / (SB(3) / LB(3))
print("c3 =", c.str(12), " 1/c3 =", (1 / c).str(12))
assert c > A(8799, 10000) and 1 / c < A(11365, 10000)
cc = A(8799, 10000)

# direct sums (planar body) + (segment)
r21 = f(2) * f(1) / f(3)
print("prism ratio =", r21.str(12)); assert r21 < cc
# (b) even order: 1/12 against f(2)
assert A(1, 12) / f(2) < cc
# (b) odd order n = 5, 7: discriminant inequality; n >= 9 by the elementary estimate
lam2 = 2 * cc * f(2)            # want i <= lam2 * n * a^2
for n in list(range(5, 400, 2)):
    p = (pi / n).cos(); l = (pi / n).sin()
    lhs = ((2 + p) / 3)**2; rhs = 4 * lam2 * n * l * p * (3 + 2*p - 2*p*p) / 6
    assert lhs < rhs
    if n in (5, 7, 9): print("n =", n, lhs.str(6), "<", rhs.str(6))
ph2 = (pi / 9)**2               # n >= 9, phi^2 <= ph2
assert 2 * lam2 * pi * (1 - A(3821, 10000) * ph2) > 1

# (a) central symmetry: R <= a0 + b0 R^2 - c0 R^-3 for all R >= sqrt(3)
beta = 4 * pi / 3 * cc * f(3)
a0, b0, c0 = fmpq(1557, 1000), fmpq(1689, 10000), fmpq(172, 100)
P = fmpq_poly([-c0, 0, 0, a0, -1, b0])      # R^3 (a0 + b0 R^2 - c0 R^-3 - R)
def ev(x): return arb(b0)*x**5 - x**4 + arb(a0)*x**3 - arb(c0)
assert ev(A(3).sqrt()) > 0 and b0 > 0
for z, mult in P.complex_roots():           # no real root >= sqrt(3)
    assert (z.imag != 0) or (z.real < A(3).sqrt())
ER = arb(a0) + 5 * arb(b0) - arb(c0) * beta
r = A(3, 8) * ER
bd = 1 / (2 * (1 - r * r).sqrt())
print("E R <=", ER.str(8), " L_K^3/f3 <=", bd.str(8)); assert bd < cc

# (c) even area profile: 1.02 alpha + m <= 2.022 on tau in [0,1)
def curve(t):
    L = 1 - t
    e = (1 + t + t*t) / 3
    v3 = t*t + 2*(L/4 - L*L/5)
    w = t**4 + 4*(L/2 - L*L + A(3,4)*L**3 - L**4/5)
    return A(102,100) * (v3.log()/3).exp() / e + w / e
N = 20000
for j in range(N):
    t = arb(fmpq(2*j + 1, 2*N), fmpq(1, 2*N))
    assert curve(t) < A(2024, 1000)
Jb = (A(6,10)*A(2024,1000)/A(102,100))**3 * (A(4,10)*A(2024,1000))**2
print("3 J <=", Jb.str(8), " ratio <=", (r21*Jb.sqrt()).str(8)); assert r21 * Jb.sqrt() < cc

# revolution bodies, large d: base case of the induction
def lhs(m): return (A(1,1).exp()/2).sqrt() * arb(m-1).sqrt() * (A(1,1).exp()/(2*pi))**A(m-2,2)
def rhs(m): return (1+A(1,m))**A(m,2) * (fact(12)*fact(m)/fact(m+12)/(m+1)).sqrt()
d0 = next(d for d in range(20, 100) if lhs(d+1) < rhs(d+1))
print("revolution bodies: d0 =", d0)
x = A(d0+1)
assert (A(1,1).exp()/(2*pi)).sqrt()*(x/(x-1)).sqrt() < ((x+1)/(x+13)).sqrt()*((x+1)/(x+2)).sqrt()
print("ALL CHECKS PASSED")
