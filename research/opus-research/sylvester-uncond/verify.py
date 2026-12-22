"""Rigorous checks for PROOF.md (exact rationals / 200-bit ball arithmetic, python-flint).
Every assertion tests an inequality marked [V].  Run: python verify.py   (not with -O)"""
from fractions import Fraction as Fr
from flint import arb, ctx, fmpq, fmpq_mpoly_ctx, Ordering
ctx.prec = 200
pi = arb.pi(); A = lambda a, b=1: arb(fmpq(a, b)); gam = lambda x: arb(x).gamma()
fact = lambda n: arb(n + 1).gamma()
f = lambda d: fact(d) / (arb(d + 1)**A(d + 1, 2) * arb(d + 2)**A(d, 2))     # L_simplex^d
LB = lambda d: gam(A(d, 2) + 1) / (pi * (d + 2))**A(d, 2)                   # L_ball^d

# --- constants of Theorem 1
star = A(13, 720) - pi**2 / 15015
c3 = star / f(3) / (A(9, 715) / LB(3))
print("c3 =", c3.str(12)); T = A(8799, 10000); assert c3 > T
assert A(1, 12) / f(2) < T and f(1) * f(2) / f(3) < T
# J_0 = 243/2000 is exactly (f_3/f_2)^2 = (3!^2/(4^4 5^3)) / (2!^2/(3^3 4^2))
assert Fr(36, 256*125) / Fr(4, 27*16) == Fr(243, 2000)

# --- Proposition 5, step 3: all coefficients of the polynomial Q are >= 0 (exact)
R = fmpq_mpoly_ctx.get(("V", "m", "g", "p", "q", "z"), Ordering.lex)
V, m, g, p, q, z = R.gens()
def integ(F, L):                       # int_0^L F dz
    out = R.from_dict({})
    for e, c in F.to_dict().items():
        k = e[5]; out += R.from_dict({e[:5] + (0,): c / (k + 1)}) * L**(k + 1)
    return out
r1 = V + (m + g)*q + m*(p - z)         # first piece, 0 <= z <= p
r2 = V + (m + g)*(q - z)               # second piece, z measured from the kink
a = integ(r1**2, p) + integ(r2**2, q)
b = integ(r1**4, p) + integ(r2**4, q)
M1 = integ(z*r1**2, p) + integ((z + p)*r2**2, q)
M2 = integ(z**2*r1**2, p) + integ((z + p)**2*r2**2, q)
Q = a**6*fmpq(243, 2000) - b**2*(M2*a - M1**2)
co = [c for c in Q.to_dict().values()]
print("Q:", len(co), "monomials, smallest coefficient", min(co)); assert min(co) > 0
assert len(co) > 100
for kill in ({"V", "g"}, {"V", "p"}):  # Q = 0 on the tetrahedron: every monomial contains V, or both g and p
    names = ("V", "m", "g", "p", "q", "z")
    assert all(any(e[names.index(s)] for s in kill) for e in Q.to_dict())

# --- (b), odd order: discriminant inequality; n >= 9 by the elementary estimate
lam2 = 2 * T * f(2)
for n in (5, 7):
    P = (pi / n).cos(); l = (pi / n).sin()
    lhs = ((2 + P) / 3)**2; rhs = 4 * lam2 * n * l * P * (3 + 2*P - 2*P*P) / 6
    print("n =", n, lhs.str(6), "<", rhs.str(6)); assert lhs < rhs
ph2 = (pi / 9)**2
assert 2 * lam2 * pi * (1 - A(3821, 10000) * ph2) > 1

# --- (a) central symmetry
s = A(835, 100); off = A(2779, 100)
for y in (A(3).sqrt(), A(13, 5)):      # rho^5 <= s rho^3 - off at both ends
    assert y**5 < s * y**3 - off
Vlow = 4 * pi / 3 * off / (s - 5)
print("|K| >=", Vlow.str(8), "if M <= 13/5; needed", A(104, 3).str(8)); assert Vlow > A(104, 3)
print("(3/104)/f3 =", (A(3, 104) / f(3)).str(8)); assert A(3, 104) / f(3) < T

# --- (c) even area profile: 1.02 alpha + kappa <= 2.024 on [0,1)
def curve(t):
    L = 1 - t; e = (1 + t + t*t) / 3
    v3 = t*t + 2*(L/4 - L*L/5); w = t**4 + 4*(L/2 - L*L + A(3, 4)*L**3 - L**4/5)
    return A(102, 100) * (v3.log()/3).exp() / e + w / e
N = 20000
for j in range(N): assert curve(arb(fmpq(2*j + 1, 2*N), fmpq(1, 2*N))) < A(2024, 1000)
Jb = (A(6, 10)*A(2024, 1000)/A(102, 100))**3 * (A(4, 10)*A(2024, 1000))**2
rc = f(1)*f(2)/f(3) * Jb.sqrt(); print("(c) ratio <=", rc.str(8)); assert rc < T

# --- Theorem 5: bodies of revolution in high dimension, m = d + 1
e1 = A(1).exp()
lhs = lambda m: A(7, 4).sqrt()*e1*A(m, m-1) * (e1/2).sqrt()*arb(m-1).sqrt()*(e1/(2*pi))**A(m-2, 2)
kap = lambda m: (1 + A(1, m))**A(m, 2) * (fact(12)*fact(m)/fact(m+12)/(m+1)).sqrt()
d0 = next(d for d in range(20, 100) if lhs(d+1) < kap(d+1)); print("revolution bodies: d0 =", d0)
x = A(d0 + 1)
assert (e1/(2*pi)).sqrt()*(x/(x-1)).sqrt() < ((x+1)/(x+13)).sqrt()*((x+1)/(x+2)).sqrt()
print("ALL CHECKS PASSED")
