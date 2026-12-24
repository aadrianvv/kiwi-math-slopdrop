"""Integer/rational interval replay for the polar-zonoid proof.
Python 3.8+; standard library only. Do not run with -O.
"""
from fractions import Fraction as R
from math import isqrt

if not __debug__:
    raise RuntimeError("assertions must be enabled")

N, J = 256, 64
S = 10**8*N*J
D = 1 << 64
M = 36

def fl(x):
    return x.numerator // x.denominator

def ce(x):
    return -fl(-x)

def rootfloor(x, d, scale):
    # floor(scale*x**(1/d)), via integer comparisons
    k = fl(x*scale**d)
    a, b = 0, scale
    while b**d <= k:
        b *= 2
    while b-a > 1:
        c = (a+b)//2
        if c**d <= k:
            a = c
        else:
            b = c
    assert a**d <= k < b**d
    return a

# Machin's identity and alternating series
def atan(q, m):
    return sum(R((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(m))

pl = R(314159265358979323846264338, 10**26)
ph = pl + R(1, 10**26)
assert pl < 16*atan(5,22)-4*atan(239,7)
assert ph > 16*atan(5,23)-4*atan(239,6)

def kappa(pi):
    a = [R(1), R(2)]
    for n in range(2,15):
        a.append(2*pi*a[-2]/n)
    return a

kl, kh = kappa(pl), kappa(ph)

def m_power_up(n):
    return (96*kh[n-1]**2/((n+1)*(n+2)))**n / kl[n]**(2*n+2)

for n in (13,14):
    assert m_power_up(n) < 1

def caps(n):
    # Returns (lower, upper) for D*G_n(arccos(c/D)).
    al = fl(D*(n-1)*kl[n-1]/(n*kh[n]))
    ah = ce(D*(n-1)*kh[n-1]/(n*kl[n]))
    p = R(n-3,2)
    last = int(p) if n%2 else M
    x = R(1)
    cs = []
    for j in range(last+1):
        if j == last:
            assert abs(x) <= 1
        cs.append(fl(x*D/((-2)**j*(1+p+j))))
        x *= (p-j)/(j+1)
    cs.reverse()
    err = 0 if n%2 else D >> M
    def cap(c):
        assert 0 <= c <= D
        u = D-c
        v = 0
        for h in cs:
            v = h + ((v*u) >> 64)
        w = isqrt((2**(n-3)*u**(n-1)*D**2)//(D**(n-1)))
        lo = (max(0, v-err)*w*al)//(D*D)
        hi = (max(0, v+err+2*len(cs))*(w+1)*ah)//(D*D) + 1
        assert 0 <= lo <= hi
        return lo, hi
    return cap

def test(n, r1000):
    den = (n+1)*(n+2)
    a = rootfloor(R(24,den)**n/kh[n]**2, 2*n,10**8)*N*J
    btop = (rootfloor(2**n/kl[n],n,10**8)+1)*N*J
    m = R(rootfloor(m_power_up(n),2*n,S)+1,S)
    k = R(rootfloor(R(n+2,12)**n*kl[n]**2,n,S),S)
    ku = R(rootfloor(R(n+2,12)**n*kh[n]**2,n,S)+1,S)
    r = R(r1000,1000)
    r0 = int(r*S)
    assert a < S < r0 < btop and r0 == r*S
    c = (n+2)/(n*r*r)
    lam = 2*(n+2)/((n+1)*r**(n+3))
    assert ku-c-lam*r**(n+1)/n < 0
    def W(q):
        return q-r+r**(n+1)*(q**(-n)-r**(-n))/n
    def F(q):
        return q**(-n-2)-r**(-n-2)-c*(q**(-n)-r**(-n))-lam*W(q)
    B = ce((W(R(1))+m-1)*D**2)
    T = fl((F(R(1))+k-1-lam*(m-1))*D**2)
    assert B > 0
    cap = caps(n)
    mult = 2 if n == 3 else 1
    def grid(x,y,l):
        assert (y-x)%l == 0
        return [x+i*((y-x)//l) for i in range(l+1)]
    def diff(f, x, sign, rounding):
        vals = [f(R(z,S)) for z in x]
        return [rounding(sign*(v-u)*D) for u,v in zip(vals, vals[1:])]
    qgrid = grid(a,r0,N)
    dw = diff(W,qgrid,-1,fl)
    df = diff(F,qgrid,-1,ce)
    assert min(dw+df) >= 0
    cells = grid(r0,btop,J)
    ntest = 0
    smallest = None
    for beta,b in zip(cells,cells[1:]):
        # First beta=r includes the case max Q <= r.
        points = grid(r0,beta,N)
        H = [2*cap(min(D,(q*D+beta-1)//beta))[0] for q in points[1:]]
        WH = sum(l*x for l,x in zip(H,diff(W,points,1,fl)))
        if WH > B:
            continue
        FH = sum(l*x for l,x in zip(H,diff(F,points,-1,fl)))
        b2 = b*b
        def cosfloor(q,C):
            return (C*q*D+isqrt((b2-q*q)*(b2-C*C)*D**2))//b2
        def low(q,C):
            if q <= C:
                return 0
            return mult*cap(min(D, cosfloor(q,C)+1))[0]
        def high(q,C):
            if q <= C:
                return 0
            return mult*cap(cosfloor(q,C))[1]
        def WL(C):
            return sum(x*low(q,C) for x,q in zip(dw,qgrid))
        # Bisection only finds a witness, not used for certification.
        C, hi = 0, b
        for _ in range(18):
            mid = (C+hi)//2
            if WL(mid)+WH >= B:
                C = mid
            else:
                hi = mid
        assert 0 <= C <= b
        assert WL(C)+WH >= B, (n,beta,'W')
        if n == 3:
            assert 2*high(r0,C) <= D
        FL = sum(x*high(q,C) for x,q in zip(df,qgrid[1:]))
        gap = T+FH-FL
        assert gap > 0, (n,beta,'F',gap)
        smallest = gap if smallest is None else min(smallest,gap)
        ntest += 1
    print(n, J-ntest, ntest, (10**6*smallest)//(D**2),flush=True)

print("n  W-rejects  F-rejects  min-F-gap-ppm-rounded-down")
for n,r in enumerate([1050,1033,1022,1018,1014,1012,1011,1008,1004,1001],3):
    test(n,r)
print("Passed all 640 cells and both large-n starts.")
