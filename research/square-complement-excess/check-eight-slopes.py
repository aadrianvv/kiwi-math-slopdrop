"""Exact rational checks for the eight-slope square-excess argument."""
from fractions import Fraction as F

I = [F(i, 16) for i in [1, 25, 49]]
T = lambda t: 1 + F(105, 4) * (t - 1) / (t - F(1, 4))
assert I[0] + I[2] == 2 * I[1]
assert list(map(T, I)) == [F(i, 4) for i in [529, 49, 81]]
roots = [F(1), F(1, 2), F(1, 4), F(5, 4), F(7, 4),
         F(23, 2), F(7, 2), F(9, 2)]
assert set([F(1), F(1, 4), *I, *map(T, I)]) == {q*q for q in roots}
H = 28980
for q in roots:
    assert (H*q).denominator == (H/q).denominator == 1
    assert 4*(H*q)*(H/q) == 4*H*H
eps_quarter = F(1, 2**40)
assert 72*H**2*eps_quarter < F(1, 5)
assert eps_quarter/H + 23*H*eps_quarter**3 < F(1, 2)

# Coefficients in the independent variables X=pi_1(g)=pi_1(h), d, e.
for t in I:
    a, b = 1/(T(t)-1), -3/(105*(t-1))
    assert (a+b, a*(T(t)-1), b*(t-1)) == (F(4,105), F(1), F(-3,105))

# The inner KT path identity and uniqueness by rational row reduction.
def vec(**terms):
    names = [c+str(i) for i in range(4) for c in "uvw"]
    return [F(terms.get(name, 0)) for name in names]

path = [
    vec(u0=1,v0=1,u1=-1,v1=-1), vec(u0=1,w0=1,u1=-1,w1=-1),
    vec(v1=1,v2=-1), vec(w1=1,w2=-1),
    vec(u2=1,v2=1,u3=-1,v3=-1), vec(w2=1,w3=-1),
]

def rank(rows):
    A = [r[:] for r in rows]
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

identity = vec(u3=1,w3=-1,u2=-1,v3=1,v0=-1,w0=1)
assert rank(path) == rank(path+[identity]) == 6
data = [vec(u0=1),vec(v0=1),vec(w0=1),vec(u2=1),vec(v3=1)]
assert rank(path+data+[vec(u3=1),vec(w3=1)]) == 12
sd = (1 + 2 + 1 - 1/F(11,6))/2
assert sd == F(19,11)
assert (1 + 1/sd)/2 == F(15,19)
print("All eight slopes, projection identities, and exponents check.")
