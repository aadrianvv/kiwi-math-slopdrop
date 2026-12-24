"""Replay for Wave 12.5 (A195806, Kauers-Koutschan Conjecture 11). Pure Python, exact arithmetic.

1. Direct enumeration of all 12-entry arrays from the source's equations for caps N = 0, 1, 2.
2. The six-parameter count (free entries c21,c22,c31,c32,c33,c53; the other six are forced, the
   system having rank 6 with these as free variables, checked by exact elimination) for N <= 10.
3. The triple sum  sum mu(q,r)(l+1)^2(l+q+r+1)^2 t^(l+2q+3r)  and the displayed rational
   function, compared coefficientwise for N <= 80. Through the proof's formula G = [S_4 Phi +
   2 S_3 E Phi + S_2 E^2 Phi] the triple sum is a proper rational function with denominator
   dividing (1-t)^5 (1-t^2)^3 (1-t^3)^3 (degree 20); the displayed one has denominator degree 14
   and numerator degree 12. Their difference times both denominators is a polynomial of degree
   < 34, so agreement of 81 coefficients proves the two rational functions equal.
4. The corrected quasipolynomial (argument n = N-1, last constant 19469) against the rational
   function for N = 1..42. Both sides are quasipolynomials of period 6 and degree <= 6 for N >= 1
   (the rational function's denominator divides (1-t^6)^7 and its numerator has degree 12), so
   agreement at 7 consecutive values in each residue class, i.e. N = 1..42, proves equality for
   all N >= 1. Also shows the printed constant 19496 gives a non-integer at N = 6.
"""
from fractions import Fraction as Fr
from itertools import product

V = ['c21','c22','c31','c32','c33','c41','c42','c43','c44','c52','c53','c54']
def eqs(x):
    g = lambda s: x[V.index(s)]
    L = [
        (g('c21')+g('c22'), g('c41')+g('c52'), g('c54')+g('c44')),
        (g('c31')+g('c32')+g('c33'), g('c31')+g('c42')+g('c53'), g('c33')+g('c43')+g('c53')),
        (g('c41')+g('c42')+g('c43')+g('c44'), g('c22')+g('c32')+g('c42')+g('c52'), g('c21')+g('c32')+g('c43')+g('c54')),
        (g('c21')+g('c31')+g('c41'), g('c52')+g('c53')+g('c54'), g('c22')+g('c33')+g('c44')),
    ]
    return all(len(set(t)) == 1 for t in L)

# 1. direct enumeration
direct = {}
for N in range(3):
    direct[N] = sum(1 for x in product(range(N+1), repeat=12) if eqs(x))
print('direct enumeration N=0,1,2:', [direct[N] for N in range(3)])

# rank / forced-variable check via exact elimination on the 8 linear equations
def coeffs():
    # each chained equality a=b=c gives a-b and b-c; extract coefficients by evaluating on unit vectors
    out = []
    def lin(k, j):
        def val(x):
            g = lambda s: x[V.index(s)]
            L = [
                (g('c21')+g('c22'), g('c41')+g('c52'), g('c54')+g('c44')),
                (g('c31')+g('c32')+g('c33'), g('c31')+g('c42')+g('c53'), g('c33')+g('c43')+g('c53')),
                (g('c41')+g('c42')+g('c43')+g('c44'), g('c22')+g('c32')+g('c42')+g('c52'), g('c21')+g('c32')+g('c43')+g('c54')),
                (g('c21')+g('c31')+g('c41'), g('c52')+g('c53')+g('c54'), g('c22')+g('c33')+g('c44')),
            ]
            return L[k][j] - L[k][j+1]
        return [val([1 if t == s else 0 for t in range(12)]) for s in range(12)]
    for k in range(4):
        for j in range(2):
            out.append(lin(k, j))
    return out
A = [[Fr(v) for v in r] for r in coeffs()]
free = [V.index(s) for s in ('c21','c22','c31','c32','c33','c53')]
dep = [i for i in range(12) if i not in free]
# solve dependent variables: A_dep * y = -A_free * x
M = [[r[i] for i in dep] + [-r[i] for i in free] for r in A]
piv = []
rr = 0
for col in range(6):
    p = next((i for i in range(rr, len(M)) if M[i][col] != 0), None)
    assert p is not None, 'dependent block singular'
    M[rr], M[p] = M[p], M[rr]
    M[rr] = [v / M[rr][col] for v in M[rr]]
    for i in range(len(M)):
        if i != rr and M[i][col] != 0:
            f = M[i][col]; M[i] = [a - f*b for a, b in zip(M[i], M[rr])]
    rr += 1
assert all(all(v == 0 for v in M[i]) for i in range(rr, len(M))), 'inconsistent / rank > 6'
sol = [M[i][6:] for i in range(6)]  # dep[i] = sum sol[i][j]*free[j]
print('rank 6 with free variables c21,c22,c31,c32,c33,c53: ok')

assert all((3*c).denominator == 1 for r in sol for c in r)
sol3 = [[int(3*c) for c in r] for r in sol]  # 3 * forced entry, integer coefficients
def param_count(N):
    cnt = 0
    for f in product(range(N+1), repeat=6):
        for r in sol3:
            v = r[0]*f[0]+r[1]*f[1]+r[2]*f[2]+r[3]*f[3]+r[4]*f[4]+r[5]*f[5]
            if v % 3 or v < 0 or v > 3*N: break
        else:
            cnt += 1
    return cnt
pc = [param_count(N) for N in range(11)]
print('six-parameter count N=0..10:', pc)
assert pc[:3] == [direct[N] for N in range(3)]

# 3. triple sum and rational function
K = 81
ts = [0]*K
for q in range(K):
    for r in range(K):
        mu = 12 if q and r else (6 if q or r else 1)
        for l in range(K):
            e = l + 2*q + 3*r
            if e >= K: break
            ts[e] += mu*(l+1)**2*(l+q+r+1)**2
num = [1,13,59,212,471,753,882,753,471,212,59,13,1]
def mul(P, Q):
    R = [0]*(len(P)+len(Q)-1)
    for i, a in enumerate(P):
        for j, b in enumerate(Q): R[i+j] += a*b
    return R
den = [1]
for f in [[1,-1]]*7 + [[1,1]] + [[1,1,1]]*3: den = mul(den, f)
rf = []
for n in range(K):
    v = (num[n] if n < len(num) else 0) - sum(den[i]*rf[n-i] for i in range(1, min(n, len(den)-1)+1))
    rf.append(v)  # den[0] = 1
assert ts == rf, 'triple sum != rational function'
assert pc == rf[:11], 'six-parameter count != rational function'
print('triple sum == rational function for N=0..%d; first terms' % (K-1), rf[:8])

# 4. corrected quasipolynomial
tab = {0:(40788,42768,20736),1:(40692,42128,20045),2:(40788,42256,19712),
       3:(40788,42768,20493),4:(40692,42128,20288),5:(40788,42256,19469)}
def qp(n, last=19469):
    a, b, c = tab[n % 6]
    if n % 6 == 5: c = last
    return Fr(130*n**6+1560*n**5+8125*n**4+23400*n**3 + a*n*n + b*n + c, 1296)
assert all(qp(N-1) == rf[N] for N in range(1, 43))
assert all(qp(N-1) == rf[N] for N in range(1, K))
print('corrected quasipolynomial at n=N-1 equals the rational function for N=1..42 (hence all N>=1)')
print('printed constant 19496 at N=6 gives', qp(5, 19496), '(non-integer); true value', rf[6])
oeis = [16,105,496,1759,5052,12469,27412,55059,102952,181543,304908,491563,765184,1155567,1699684,
        2442553,3438468,4752283,6460432,8652429,11432392,14920189,19253232,24588229,31102456,
        38995845,48492976,59844451,73329300]
assert rf[1:30] == oeis
print('OEIS A195806 data terms N=1..29 agree')
print('ALL CHECKS PASSED')
