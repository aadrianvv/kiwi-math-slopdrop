from math import comb
from collections import defaultdict
from sympy import Poly, symbols

t, w, A = symbols("t w A")
q = 2 + A
z = t*w**2
D, Q, V = q - 1 + 2*t, q + t, q + t*z
H = q*(1-z) + z*(1-t)
B0 = 2*Q - t*(2-t-z)
L0 = (Q-1)*B0 + 2*Q*t*(1-t)
P = Poly((q+1)*H*V*L0 - (w-z)*D*Q*V*L0
         - q*(2-t-z)*B0*D*H, t, w, A)
assert tuple(P.degree(x) for x in (t,w,A)) == (8,6,5)

C = defaultdict(int)
for (i,j,k), b in P.terms():
    for r in range(9-i):
        for s in range(7-j):
            C[i+r,j+s,k] += int(b)*comb(8-i,r)*comb(6-j,s)
C = {key:v for key,v in C.items() if v}
assert set(C) == {(i,j,k) for i in range(9)
                  for j in range(6) for k in range(6)}
assert [min(C[i,j,k] for i in range(9) for j in range(6))
        for k in range(6)] == [16,56,76,50,16,2]
print("324 exact coefficient slots verified")
