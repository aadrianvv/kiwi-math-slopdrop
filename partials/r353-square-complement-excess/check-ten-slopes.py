"""Exact rational checks for the ten-slope square-excess argument."""
from fractions import Fraction as F

I = [1089, 529, 81, 729]
T = lambda t: 1 + F(4*(t-1), t-441)
assert list(map(T, I)) == [F(625,81), F(25), F(1,9), F(100,9)]
roots = [F(i) for i in [1,21,33,23,9,27,5]]+[F(25,9), F(1,3), F(10,3)]
assert set([1, 441, *I, *map(T, I)]) == {q*q for q in roots}
H = 2390850
for q in roots:
    assert (H*q).denominator == (H/q).denominator == 1
    assert 4*(H*q)*(H/q) == 4*H*H
eps_quarter = F(1, 2**60)
assert 88*H**2*eps_quarter < F(1, 5)
assert min(roots) >= F(1, 4) and max(roots) <= 33
assert eps_quarter/H + 66*H*eps_quarter**3 < F(1, 2)

# Coefficients in the independent variables X=pi_1(g)=pi_1(h), d, e.
for t in I:
    a, b = 1/(T(t)-1), F(110,t-1)
    assert (a+b, a*(T(t)-1), b*(t-1)) == (F(1,4), F(1), F(110))

# Row coordinates X,d,e,X',d',e'. Verify (3) and the reconstruction.
assert [x-I[0] for x in I] == [0,-560,-1008,-360]
pairs = [[1,-560,0,-1,560,0], [1,0,-1008,-1,0,1008]]
X, Xp, ep = [1,0,0,0,0,0], [0,0,0,1,0,0], [0,0,0,0,0,1]
A, B, C = [1,-1008,0,0,0,0], [1,0,-560,0,0,0], [0,0,0,1,-360,0]
def lin(*terms):
    return [sum(F(c)*v[i] for c,v in terms) for i in range(6)]
def rank(rows):
    A = [list(map(F,r)) for r in rows]
    k = 0
    for j in range(len(A[0])):
        pivot = next((i for i in range(k,len(A)) if A[i][j]), None)
        if pivot is None:
            continue
        A[k], A[pivot] = A[pivot], A[k]
        A[k] = [t/A[k][j] for t in A[k]]
        for i in range(k+1,len(A)):
            A[i] = [x-A[i][j]*y for x,y in zip(A[i],A[k])]
        k += 1
    return k

assert rank(pairs) == 2
first = lin((4,X), (5,Xp), (-14,C), (5,A))
second = lin((5040,ep), (-14,C), (5,A), (9,B))
assert rank(pairs+[first, second]) == 2
assert rank(pairs+[A,B,C,ep]) == 5
# e' determines h', whence X' is available.
assert rank(pairs+[A,B,C,ep,Xp]) == 6
sd = (1 + 2 + 1 - 1/F(7,4))/2
assert sd == F(12,7)
excess = (1+1/sd)/2
assert excess == F(19,24)
assert excess - F(1,2) == F(7,24)
assert 2*excess == F(19,12)
print("All ten slopes, projection identities, and exponents check.")
