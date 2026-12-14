"""Exact integer replay: words, strip coefficients and the two majorants.
Run with Python 3 (standard library), without -O. No numerical packages.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial

if not __debug__:
    raise RuntimeError("assertions required")


def words():
    small = {}
    for length in range(1, 8):
        for letters in product("ABab", repeat=length):
            p = "".join(letters)
            if any(x + x.swapcase() in p+p for x in p):
                continue
            if p != min(p[i:] + p[:i] for i in range(length)):
                continue
            if not p.count("A")-p.count("a") > p.count("B")-p.count("b") > 0:
                continue
            x, y, z, w = 1, 0, 0, 1
            for c in p:
                h = 2 if c.isupper() else -2
                if c.upper() == "A":
                    y, w = y+h*x, w+h*z
                else:
                    x, z = x-h*y, z-h*w
            if abs(x+w) <= 14:
                small[p] = x+w
    assert small == {"AAB": -6, "AAAB": -10, "AAAAB": -14,
                     "AABAB": 10, "AABABAB": -14}
    print("cyclic words:", small)


# Real closed intervals, endpoints stored times S.
S = 10**36


def up(p, q):
    return -((-p)//q)


class I:
    def __init__(self, l, r):
        assert isinstance(l, int) and isinstance(r, int) and l <= r
        self.l, self.r = l, r

    def __add__(a, b):
        return I(a.l+b.l, a.r+b.r)

    def __neg__(a):
        return I(-a.r, -a.l)

    def __sub__(a, b):
        return a + (-b)

    def __mul__(a, b):
        z = (a.l*b.l, a.l*b.r, a.r*b.l, a.r*b.r)
        return I(min(z)//S, up(max(z), S))

    def __truediv__(a, b):
        assert b.l > 0
        return a * I(S*S//b.r, up(S*S, b.l))

    def mag(a):
        return max(-a.l, a.r)


def R(p, q=1):
    assert q > 0
    return I((p*S)//q, up(p*S, q))


class Z:
    def __init__(self, x, y=R(0)):
        self.x, self.y = x, y

    def __add__(a, b):
        return Z(a.x+b.x, a.y+b.y)

    def __neg__(a):
        return Z(-a.x, -a.y)

    def __sub__(a, b):
        return a + (-b)

    def __mul__(a, b):
        return Z(a.x*b.x-a.y*b.y, a.x*b.y+a.y*b.x)

    def __truediv__(a, b):
        d = b.x*b.x+b.y*b.y
        return a * Z(b.x/d, -b.y/d)

    def mag(a):
        return a.x.mag()+a.y.mag()


def C(p, q=1):
    return Z(R(p, q))


i = Z(R(0), R(1))
one = C(1)


def exp(z):
    assert z.mag() <= 64*S
    w = z / C(64)
    v = one
    for j in range(35, 0, -1):
        v = one + v*w/C(j)
    # |z/64| <= 1, so omitted tail <= 3/36! < 1/S.
    assert 3*S < factorial(36)
    v = v + Z(I(-1, 1), I(-1, 1))
    for _ in range(6):
        v = v*v
    return v


def atan_recip(k):
    # Alternating series bounded by successive partial sums.
    v = R(0)
    for n in range(32):
        v = v+R((-1)**n, (2*n+1)*k**(2*n+1))
    return I(v.l, (v+R(1, 65*k**65)).r)


pi = R(16)*atan_recip(5)-R(4)*atan_recip(239)
L = I(R(22924316695611776, 10**16).l, R(22924316695611778, 10**16).r)
rt = I(R(24494897427831780, 10**16).l, R(24494897427831782, 10**16).r)
assert rt.l**2 < 6*S*S < rt.r**2
for b in (L.l, L.r):
    x = Z(I(b, b))
    y = (exp(x)+exp(-x)).x
    assert (y.r < 10*S if b == L.l else y.l > 10*S)


def sample(t, theta):
    s = 1 if t == 1 else -1
    alpha = -i*Z(R(s)*L/pi)
    u = exp(alpha*i*Z(theta))
    tau = C(3)+Z(rt)*(u+i)/(u-i)
    dtau = -C(2)*i*Z(rt)*alpha*u/((u-i)*(u-i))
    D = alpha*(one-C(2)*u/(u-i))
    q = exp(i*Z(pi)*tau)
    assert 10000*(q.x.mag()**2+q.y.mag()**2) < 23**2*S*S
    nums, dens = C(0), C(0)
    qpow = one
    for n in range(43):
        if t == 1:
            c = 1 if n == 0 else 2*int(n in (1, 4, 9, 16, 25, 36))
        else:
            c = int(n in (0, 2, 6, 12, 20, 30, 42))
        nums, dens = nums+C(n*c)*qpow, dens+C(c)*qpow
        qpow = qpow*q
    # Error at most sum_{n>=43} 2 n (23/100)^n.
    r = F(23, 100)
    assert 2*r**43*(43-42*r)/(1-r)**2 < F(1, 10**23)
    e = I(-S//10**23, S//10**23)
    err = Z(e, e)
    d = (nums+err)/(dens+err) + (C(0) if t == 1 else C(1, 4))
    return D+C(4)*dtau*i*Z(pi)*d


# Upper bounds on |h_j| in millionths, positive then negative.
H = {
    1: ([752000, 163000, 11000, 2500, 200, 40, 10, 10, 10, 10],
        [123000, 43000, 3000, 300, 100, 30, 10, 10, 10, 10]),
    2: ([2189000, 267000, 34000, 4000, 500, 60, 10, 10, 10, 10],
        [28000, 15000, 4000, 300, 100, 30, 10, 10, 10, 10]),
}


def fourier(t):
    N = 24
    theta = [pi*R(2*j, N) for j in range(-12, 12)]
    vals = [sample(t, a) for a in theta]
    for n in range(-10, 11):
        d = C(0)
        for v, a in zip(vals, theta):
            d = d + v*exp(-i*C(n)*Z(a))
        d = d/C(N)
        err = F(6001, 6**(N-abs(n)))
        if not n:
            assert F((d+C(t)).mag(), S)+err < F(1, 10)
        else:
            cap = H[t][n < 0][abs(n)-1]
            assert F(d.mag(), S)+err < F(abs(n)*cap, 10**6)
    print("t =", t, ": winding and Fourier bounds passed")

# Nonnegative coefficients folded modulo Z^m - 1. Entries still times S.
m = 20
r = F(161, 1000)


def ceil(x):
    return up(x.numerator, x.denominator)


def mul(a, b, divisor=1):
    w = [0]*(2*m)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            w[j+k] += x*y
    return [up(w[j]+w[j+m], S*divisor) for j in range(m)]


def majorant(t, l, u):
    assert -323 <= l < u <= 323
    # Tail after |n| <= 16: each P_n <= 2*r^|n|, hence for
    # P_n, |n|P_n and |n-t|P_n use this common tail over both signs.
    tail = 4*r**17*(19-18*r)/(1-r)**2
    P, Q, D = ([ceil(S*tail)]*m for _ in range(3))
    for n in range(1, 17):
        for j, a, b in ((n, 323-l, 323+u), (-n, 323+u, 323-l)):
            p = 2*(a+b*r**(2*n))*r**n/(1000*(1-r**(4*n)))
            P[j % m] += ceil(S*p)
            Q[j % m] += ceil(S*n*p)
            D[j % m] += ceil(S*abs(j-t)*p)
    p, q = F(27, 100), F(32, 100)
    assert sum(P) < S*p and sum(Q) < S*q
    W = Q
    for k in range(2, 33):
        W = mul(W, Q)
        for n in range(m):
            D[n] += up(W[n], k)
    rem = q**33/(1-q)
    # Exponentials, reusing P^k/k!.
    V = [[S]+[0]*(m-1)]
    for k in range(1, 33):
        V.append(mul(V[-1], P, k))
    for j in range(1, 11):
        E = [sum(v[n]*j**k for k, v in enumerate(V)) for n in range(m)]
        er = ceil(S*2*(j*p)**33/factorial(33))
        for sign in (1, -1):
            h = H[t][sign < 0][j-1]
            shift = sign*j
            fac = exp(C(j*(u if sign > 0 else -l), 1000)).x.r
            for n in range(m):
                D[(n+shift) % m] += up(h*fac*(E[n]+er), S*10**6)
    b = F(exp(C(593, 1000)).x.r, S*6)
    assert b < 1
    rem += 6000*b**11/(11*(1-b))
    D = [d+ceil(S*rem) for d in D]
    return r*D[1]/S, sum(r**n*D[n % m] for n in range(2, m+2))/(S*(1-r**m))


def certify(t):
    # 65 overlapping-endpoint intervals, covering [-.323,.323].
    vals = [majorant(t, l, min(323, l+10)) for l in range(-323, 323, 10)]
    a, b = (max(v) for v in zip(*vals))
    assert a < (F(21, 100) if t == 1 else F(54, 100))
    assert b < F(25, 1000)
    print("t =", t, ": upper millionths", ceil(10**6*a), ceil(10**6*b))


if __name__ == "__main__":
    words()
    for t in (1, 2):
        fourier(t)
        certify(t)
