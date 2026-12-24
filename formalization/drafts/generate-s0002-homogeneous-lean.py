#!/usr/bin/env python3
"""Generate exact integer input and per-box polynomial source, not a proof.
The emitted theorem checks real evaluation given the finite certificate. Kernel
positivity checks must be replayed and may need bounded arithmetic batching.
"""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import json,sys
p=Path(sys.argv[1]); C=[(i,j,int(a),int(b)) for i,j,a,b in json.loads(p.read_text())]
D=24
N=lcm(6,*(b*(2**i)*(D**(2*i+3*j)) for i,j,a,b in C))
print('import KiwiLean.S0002.DensePolyCertificate\nimport Mathlib.Tactic.NormNum\n\nnamespace KiwiLean.S0002.HomogeneousInput\nopen DensePolyCertificate\n\ndef L : Poly := [[1,1],[1,1]]')
print(f'def denominator : ℤ := {N}')
print('def terms : List (ℕ × ℕ × ℤ) := [')
print(',\n'.join(f'  ({i},{j},{a*(N//(b*2**i*D**(2*i+3*j)))})' for i,j,a,b in C)+']')
print('''
def rNumerator (X Y Z : Poly) : Poly :=
  addPoly (scalePoly 3 (addPoly (addPoly (powPoly X 2) (powPoly Y 2)) (powPoly Z 2)))
    (scalePoly (-576) (powPoly L 2))

def tNumerator (X Y Z : Poly) : Poly := scalePoly 27 (mulPoly (mulPoly X Y) Z)

def accumulate (R T : Poly) : List (ℕ × ℕ × ℤ) → Poly
  | [] => scalePoly (- (denominator / 6)) (powPoly L 24)
  | (i,j,a) :: rest => addPoly
      (scalePoly a (mulPoly (mulPoly (powPoly R i) (powPoly T j)) (powPoly L (24 - 2*i - 3*j))))
      (accumulate R T rest)
''')
for k,(u0,u1,v0,v1) in enumerate([(Q(0),Q(1,2),Q(0),Q(1,2)),(Q(0),Q(1,2),Q(1,2),Q(1)),(Q(1,2),Q(1),Q(0),Q(1))]):
 xyz=lambda u,v:(1-u/2-Q(2,3)*(1-u)*v,u/2+Q(1,3)*(1-u)*v,Q(1,3)*(1-u)*v)
 for l,P in enumerate('XYZ'):
  a=[[int(D*xyz(u,v)[l]) for v in [v0,v1]] for u in [u0,u1]]
  print(f'def {P}{k} : Poly := {a}')
 print(f'def cert{k} : Poly := accumulate (rNumerator X{k} Y{k} Z{k}) (tNumerator X{k} Y{k} Z{k}) terms')
print('''
/-! The three `polyNonneg certk = true` tests are intentionally not asserted
until they have passed kernel reduction. To avoid a giant term, each degree
power and partial sum can be certified against an explicit integer table and
rewritten to the verified table before checking the next operation. -/
end KiwiLean.S0002.HomogeneousInput''')
