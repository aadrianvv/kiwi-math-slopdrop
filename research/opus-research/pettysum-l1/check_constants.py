"""Interval-arithmetic check of the two elementary inequalities used in PROOF.md (python-flint).
(10'): b^2 - (1-2^(b-1)) + b2/3 + b4/4 >= 1/200  and  b^2 - (2^(b-1)-b) >= 1/4 - 0.21  for 1/2 <= b <= 1
(20) : 2^(-b)(1-P) + (P^(1/b)/2 + 1/4)^b <= 0.998 at P = 0.49 for 1/2 <= b <= 1"""
from flint import arb, ctx
ctx.prec = 80
n = 20000; ok1 = ok2 = ok3 = True; P = arb(49)/100; m1 = m3 = None
for i in range(n):
    b = (arb(2*i+1)/(2*n)+1)/2 + arb(0, 1)/(4*n)*arb("1.0001")          # covers [1/2,1]
    two = arb(2)**(b-1); b2 = b*(1-b)/2; b4 = b*(1-b)*(2-b)*(3-b)/24
    x = b*b-(1-two)+b2/3+b4/4; y = b*b-(two-b); z = arb(2)**(-b)*(1-P)+(P**(1/b)/2+arb(1)/4)**b
    ok1 &= bool(x > arb(1)/200); ok2 &= bool(y > arb("0.04")); ok3 &= bool(z < arb("0.998"))
    m1 = min(m1, float(x.lower())) if m1 is not None else float(x.lower()); m3 = max(m3, float(z.upper())) if m3 is not None else float(z.upper())
print("(10'):", ok1, ok2, "min", m1, "  (20):", ok3, "max", m3)
