"""Independent numerical check, not used in the proof. Needs NumPy and SciPy."""
import numpy as np
from scipy.special import roots_jacobi, roots_legendre
from scipy.interpolate import CubicSpline

R = 0.1
c = 1.0

# k=2 gives m=2 and beta=1/2. Use Gauss-Jacobi for the beta average.
# The variable y=(1-x)/2=1-v multiplies (r-s); v has Beta(1/2,3/2) law.
nodes, weights = roots_jacobi(12, 0.5, -0.5)
weights = weights / weights.sum()

def solve(n):
    r = np.linspace(0, R, n+1)
    w = np.zeros(n+1)
    w[:-1] = np.exp(-R/(R-r[:-1]))  # flat at R, scaled for visible displacement
    ds = R/n
    def integ(p):
        return np.r_[ds*np.cumsum((p[1:]+p[:-1])[::-1]/2)[::-1], 0]
    # Sample the triangular integration region.
    i, j = np.triu_indices(n+1)
    keep = (w[i] > 0) & (w[j] > 0)
    i, j = i[keep], j[keep]
    gap = r[j]-r[i]
    quadrature = (w[j]/w[i])**2 * np.where(i == j, ds/2, ds)
    def tail(z, p, a):
        # Q=1/(sqrt(z*z+4*t*B)+z+2*t*p) with t=r-x and B=z*p+(1+r)*p*p.
        z, p = z[j], p[j]
        B = z*p+(1+r[j])*p*p
        K = np.zeros_like(gap)
        for x, weight in zip(nodes, weights):
            y = (1-x)/2
            t = y*gap
            D = np.sqrt(z*z+4*t*B)
            V = D+z+2*t*p
            V1 = 2*B/D+2*p
            V2 = -4*B*B/D**3
            q1 = -V1/V**2
            q2 = 2*V1**2/V**3-V2/V**2
            K += weight*(2*y*q1 + gap*y*y*q2)
        return np.bincount(i, weights=quadrature*K*a[j]**2, minlength=n+1)
    u = np.ones(n+1)
    f = c+integ(w)
    left = 1/f + 2*tail(f, -w, u)
    for count in range(50):
        g = c-integ(w*u)
        new = np.sqrt(g*(left-2*tail(g, w*u, u)))
        error = np.max(np.abs(new-u))
        u = new
        if error < 1e-14:
            break
    assert error < 1e-14
    return r, w, u

# Direct check via the polar angle theta *in the plane*.
# Here no Abel kernel, rationalization, or integrated boundary term is used.
theta_nodes, theta_weights = roots_legendre(500)
def check(r, slope, s):
    p = CubicSpline(r, slope)
    P = p.antiderivative()
    stop = np.arctan(np.sqrt((R-s)/(1+s)))
    theta = stop*(theta_nodes+1)/2
    t = np.tan(theta)
    x = s + (1+s)*t*t
    h = c + P(x)-P(R)
    rho = np.sqrt(1+x)*h
    drho = np.sqrt(1+x)*t*(h+2*(1+x)*p(x))
    return 2*stop*np.dot(theta_weights, np.hypot(rho,drho))  # both caps, both halves

for n in (32,64,128,256,512):
    r,w,u=solve(n)
    s=np.linspace(0,R,82)[:-1]
    d=np.array([check(r,-w,x)-check(r,w*u,x) for x in s])
    g=CubicSpline(r,w*u).antiderivative()
    f=CubicSpline(r,-w).antiderivative()
    print(f"n={n:3} f(0)={c-f(R)+f(0):.10f} g(0)={c-g(R)+g(0):.10f} "
          f"u(0)={u[0]:.10f} max |perimeter gap|={abs(d).max():.4e}")
