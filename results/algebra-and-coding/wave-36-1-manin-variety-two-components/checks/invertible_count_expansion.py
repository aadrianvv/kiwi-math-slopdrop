"""SANITY-ONLY: expand the weighted count of the 'invertible size-two count' section.

Uses the line-type counts (split, Jordan, irreducible) and the weights nu of PROOF.md
and checks that  t(M_2^2-t^4) + 2t^2(M_1^2-t^2) + t^4 + correction
equals q(q+1)(q-1)^4(q^5+q^4-3q^3+4q^2-6q+4), as polynomials in q.  Needs sympy.
"""
import sympy as sp

q = sp.symbols('q')
t = q - 1
types = [(q*(q+1)/2, q-2), (q+1, q-1), (q*(q-1)/2, q)]   # (number of lines, nu_l)
assert sp.expand(sum(a for a, _ in types) - (q**2+q+1)) == 0
M = lambda j: t**j + t*sum(a*v**j for a, v in types)
Z = t*(M(2)**2 - t**4) + 2*t**2*(M(1)**2 - t**2) + t**4
C = sum(a*(2*t**4*v**2 + 4*t**4*v**3 + (t**4 - t**3)*v**4) for a, v in types)
target = q*(q+1)*(q-1)**4*(q**5+q**4-3*q**3+4*q**2-6*q+4)
assert sp.expand(Z + C - target) == 0
print('invertible n=2 count expands to', sp.factor(Z + C))
