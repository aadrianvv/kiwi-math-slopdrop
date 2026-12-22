"""Interval-arithmetic check (python-flint) of the inequality (20) of PROOF.md:
2^(-b)(1-P) + (P^(1/b)/2 + 1/4)^b <= 0.98 at P = 0.48 for all 1/2 <= b <= 1."""
from flint import arb, ctx
ctx.prec = 80
n = 20000; ok = True; P = arb(48)/100; m = 0.0
for i in range(n):
    b = (arb(2*i+1)/(2*n)+1)/2 + arb(0, 1)/(4*n)*arb("1.0001")          # these balls cover [1/2,1]
    z = arb(2)**(-b)*(1-P)+(P**(1/b)/2+arb(1)/4)**b
    ok &= bool(z < arb("0.98")); m = max(m, float(z.upper()))
print("(20):", "TRUE" if ok else "FALSE", "max upper bound", m)
