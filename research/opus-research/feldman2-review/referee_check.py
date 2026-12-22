"""Referee's floating-point check of c0 (independent of the author's check.py: theta functions, not K).
Curvature -1: Lambda: H -> C\\{0,1}, density at Lambda(tau) is 1/(Im tau * |Lambda'(tau)|),
Lambda = theta2^4/theta3^4, Lambda' = i pi Lambda (1-Lambda) theta3^4."""
import mpmath as mp
def lam_at_tau(t):
    q = mp.exp(1j*mp.pi*t); t2, t3 = mp.jtheta(2,0,q), mp.jtheta(3,0,q)
    L = (t2/t3)**4
    return L, 1/(mp.im(t)*abs(mp.pi*L*(1-L)*t3**4))
def lam(z):                       # density via tau = i K(1-z)/K(z)
    z = mp.mpc(z); L, v = lam_at_tau(1j*mp.ellipk(1-z)/mp.ellipk(z))
    assert abs(L-z) < 1e-9*max(1,abs(z)); return v
H = mp.gamma(0.25)**4/(4*mp.pi**2)            # 4.3769...
L, v = lam_at_tau(mp.mpc(1,1)); print("Lambda(1+i) =", mp.nstr(L,8), " density", mp.nstr(v,10), " 1/H =", mp.nstr(1/H,10))
assert abs(L+1) < 1e-10 and abs(v-1/H) < 1e-10
# derivative formula by finite difference
t, h = mp.mpc(.3,.8), mp.mpf(10)**-6
d = (lam_at_tau(t+h)[0]-lam_at_tau(t-h)[0])/(2*h); L, v = lam_at_tau(t); assert abs(1/(mp.im(t)*abs(d))-v) < 1e-7
# curvature -1: Laplacian(log lam) = lam^2
z, h = mp.mpc(-.7,.9), mp.mpf('1e-3'); f = lambda z: mp.log(lam(z))
assert abs((f(z+h)+f(z-h)+f(z+1j*h)+f(z-1j*h)-4*f(z))/h**2 - lam(z)**2) < 1e-5
# Hempel's bound, curvature -1 form: lam >= 1/(|z|(|log|z||+H)); its minimum on |z|<=sqrt2 is a proof-grade c0
mn = min((lam(r*mp.expjpi(a)), r, a) for r in [mp.sqrt(2)*k/30 for k in range(1,31)] for a in [mp.mpf(k)/24+mp.mpf('.003') for k in range(48)]
         )
for r in (.1,.5,.9,1.2,mp.sqrt(2)):
    for a in (.1,.5,.9,.999): assert lam(r*mp.expjpi(a)) >= 1/(r*(abs(mp.log(r))+H)) - 1e-10
r = mp.sqrt(2); print("grid min", mp.nstr(mn[0],8), "at r, arg/pi =", mp.nstr(mn[1],5), mp.nstr(mn[2],5), " lam(-sqrt2) =", mp.nstr(lam(-r+1e-12j),8))
print("Hempel lower bound on |z| <= sqrt 2:", mp.nstr(min(1/(s*(abs(mp.log(s))+H)) for s in [r*k/2000 for k in range(1,2001)]),8))
print("ok")
