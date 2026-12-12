"""Small colex checks and numerical exploration for proportional cutsets."""
from math import comb, floor, log


def inherited(n, k, blocked):
    """Kruskal--Katona clique count for a colex prefix at rank k."""
    out = 0
    top = n
    for j in range(k, 0, -1):
        if not blocked:
            break
        while comb(top, j) > blocked:
            top -= 1
        blocked -= comb(top, j)
        out += comb(top, j + 1)
        top -= 1
    assert blocked == 0
    return out


def feasible(n, numerator, denominator):
    """Decide the budget n*alpha = numerator/denominator exactly."""
    blocked = 0
    for k in range(1, n):
        total = comb(n, k)
        blocked += (numerator * total) // (n * denominator)
        if blocked >= total:
            return True
        blocked = inherited(n, k, blocked)
    return False


def grid_threshold(n, grid=10**8):
    lo, hi = 0, n * grid
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if feasible(n, mid, grid):
            hi = mid
        else:
            lo = mid
    return hi / grid


def drift(p, x):
    """Evaluate the two Bernoulli branches with a floating point cutoff."""
    q = 1 - p
    scale = 1.
    value = 0.
    while scale > 1e-14 and 0 < x < 1:
        if p < .1 and x < .9 * q:
            # Combine a run of initial zero bits into a single step.
            run = floor(log(x) / log(q))
            weight = q ** run
            value -= scale * run * x / q
            x /= weight
            scale *= weight
        elif x <= q:
            value -= scale * x / q
            x /= q
            scale *= q
        else:
            value -= scale * (1 - x) / p
            x = (x - q) / p
            scale *= p
    return value


def midpoint(c, mesh):
    """Start at p=1/mesh with zero initial mass. No error certificate."""
    x = 0.
    for i in range(1, mesh // 2):
        slope = c + drift(i / mesh, x)
        x += (c + drift((i + .5) / mesh, x + slope / (2 * mesh))) / mesh
    return x


def estimate(mesh):
    lo, hi = 1., 4.
    for _ in range(26):
        mid = (lo + hi) / 2
        if midpoint(mid, mesh) > .5:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


if __name__ == "__main__":
    for n in (50, 100, 200):
        print(f"n = {n:3d}  grid upper bound {grid_threshold(n):.8f}", flush=True)
    for mesh in (2000, 4000, 8000):
        print(f"mesh = {mesh}  ODE estimate {estimate(mesh):.7f}", flush=True)
