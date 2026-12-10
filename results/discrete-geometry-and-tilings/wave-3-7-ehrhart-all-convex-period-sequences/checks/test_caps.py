"""SANITY-ONLY (Wave 3.7, Section 2): Ehrhart quasi-polynomials of the two rational-apex caps Q+ and Q-,
computed by exact lattice-point counting, against the Bernoulli prediction of the averaged p-pivot.
Part 2 (prediction only) records for which U the two pivots have opposite signs."""
import sys
from fractions import Fraction as Fr
from qp import count, quasi, least_period, pivot
from math import comb
import sympy

def cap_rows(D, U, p, sign):
    n = D - 1
    rows = []
    for i in range(n):
        a = [0] * D; a[i] = -1; rows.append((a, 0))
    a = [0] * D; a[-1] = -1; rows.append((a, 0))
    if sign > 0:   # apex height 1/p : sum x + U p y <= U
        rows.append(([1] * n + [U * p], U)); h = Fr(1, p)
    else:          # apex height U - 1/p : (pU-1) sum x + pU y <= U(pU-1)
        rows.append(([p * U - 1] * n + [p * U], U * (p * U - 1))); h = Fr(p * U - 1, p)
    box = [(0, U)] * n + [(0, h)]
    return rows, box, h

def bern_pivot(D, U, p, sign):
    """Prediction of Section 2: averaged p-pivot of the degree-0 periodic part."""
    t = sympy.symbols('t')
    n = D - 1
    P = p * U
    if sign > 0:
        base = sympy.Poly(sympy.binomial(t + n, n).expand(func=True), t)
    else:
        base = sympy.Poly(sympy.expand(sympy.expand_func(sympy.binomial(t + n - 1, n - 1)) - sympy.expand_func(sympy.binomial(t + n, n))), t)
    primes = sympy.primefactors(p)
    tot = Fr(0)
    for (j,), cj in base.terms():
        l = j + 1
        phi = Fr(1)
        for s in primes:
            phi *= 1 - Fr(1, s**l)
        Bl = Fr(str(sympy.bernoulli(l, 0))) if l != 1 else Fr(-1, 2)
        tot += Fr(str(cj)) * (-Fr(P)**j * Bl / l) * phi
    return tot

def main():
  ok = True
  for D in (2, 3, 4):
      for p in (2, 3, 4, 6):
          if D == 4 and p > 3:
              continue
          signs_by_U = []
          for U in range(1, (9 if D < 4 else 5)):
              res = []
              for sign in (+1, -1):
                  rows, box, h = cap_rows(D, U, p, sign)
                  c = quasi(lambda k: count(rows, box, k), D, p)
                  # only the constant coefficient may be periodic
                  assert all(least_period(c[i]) == 1 for i in range(1, D + 1)), (D, p, U, sign)
                  piv = pivot(c[0], p)
                  pred = bern_pivot(D, U, p, sign)
                  if piv != pred:
                      ok = False
                      print("MISMATCH", D, p, U, sign, piv, pred)
                  res.append(piv)
              signs_by_U.append((U, res[0], res[1]))
          # find threshold from which signs are opposite and nonzero (for the tested range)
          opp = [U for U, a, b in signs_by_U if a * b < 0]
          print(f"D={D} p={p}: pivots(Q+,Q-) by U:", [(U, float(a), float(b)) for U, a, b in signs_by_U][:4], "... opposite-sign U's:", opp)
  print("ALL PIVOT FORMULAS MATCH" if ok else "FAIL")

def opposite_signs():
    for D in range(2, 9):
        for p in (2, 3, 4, 5, 6, 12):
            thr = 0
            for U in range(1, 150):
                a = bern_pivot(D, U, p, 1); b = bern_pivot(D, U, p, -1)
                if not (a * b < 0):
                    thr = U
            print(f"D={D} p={p}: predicted pivots of Q+ and Q- have opposite signs for all tested U (<150) > {thr}")

if __name__=="__main__":
    main()
    if "--signs" in sys.argv:
        opposite_signs()
