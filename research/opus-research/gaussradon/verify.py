#!/usr/bin/env python3
"""Finite part of the proof: log-concavity of q_k(n,d) for d <= D and d+2 <= n < N(d).

All decisions are made with ball arithmetic (python-flint, arb) or exact integers.
Usage:  python verify.py D        (D = 12 is the case quoted in STATUS.md)

Notation (STATUS.md): m=a+b, beta(a,b)=angle of C_{a,b};
 I_{m,N}(i) = E Phi(T)^i Phi(-T)^{N-i},  T ~ N(0,1/m);
 v_{m-1}(n,k) = sum_{a+b=m} C(k,a) C(l,b) beta(a,b) I_{m,n-m}(k-a),  l=n-k;   v_0(n,k)=1/C(n,k);
 1-q_k(n,d) = 2 sum_{1<=m<=d, m=d mod 2} v_{m-1}(n,k).
"""
import sys, time
from math import comb, log, ceil, sqrt, pi as fpi, lgamma
from flint import arb, ctx, fmpq

D = int(sys.argv[1]) if len(sys.argv) > 1 else 12
S2 = lambda: arb(2).sqrt()

def ball(r):            # [-r, r]
    return arb(0, r)

def moments(m, N, K, digits_nats):
    """rigorous balls for I_{m,N}(i), i=0..K, by the trapezoidal rule on f(x)=phi(x)Phi(x/sqrt m)^i Phi(-x/sqrt m)^{N-i}.
    Strip bound:  |Phi(x+ib)| <= exp(0.201 b^2 e^{b^2}) and |phi(x+ic)| <= phi(x) e^{c^2/2}, b=c/sqrt m, so
    |trapezoid - integral| <= 2 M/(e^{2 pi c/h}-1),  M = exp(c^2/2 + 0.201 N b^2 e^{b^2}).
    Truncation at |x|<=R: omitted sum <= 2 * sum_{j h > R} h phi(j h) <= 2 * integral_R^inf ... <= 2 phi(R)/R (phi decreasing, first omitted node > R)."""
    G = digits_nats
    A = 0.5 + 0.25 * N / m                       # heuristic choice of c,h; the bound below is rigorous for any choice
    c = min(sqrt(G / A), 0.4 * sqrt(m)); 
    need = G + c * c / 2 + 0.201 * N * c * c / m * 2.718281828 ** (c * c / m)
    h_inv = int(ceil(need / (2 * fpi * c))) + 1
    R = int(ceil(sqrt(2 * G))) + 1
    h = arb(1) / h_inv
    cc = arb(c); b2 = cc * cc / m
    err = 2 * (cc * cc / 2 + arb("0.201") * N * b2 * b2.exp()).exp() / ((2 * arb.pi() * cc / h).exp() - 1)
    err += 2 * (-arb(R * R) / 2).exp() / (2 * arb.pi()).sqrt() / R
    rm = arb(m).sqrt(); s2 = S2(); acc = [arb(0)] * (K + 1)
    nrm = h / (2 * arb.pi()).sqrt()
    for j in range(-R * h_inv, R * h_inv + 1):
        x = h * j; t = x / rm / s2
        P = (-t).erfc() / 2; Q = t.erfc() / 2
        w = nrm * (-x * x / 2).exp()
        if K == N:
            cur = w * Q ** N
        else:
            cur = w * Q ** N
        r = P / Q
        for i in range(K + 1):
            acc[i] += cur; cur = cur * r
    e = ball(err.upper())
    return [s + e for s in acc]

class Mom:
    """cache; uses I_{m,N}(i) = I_{m,N+1}(i) + I_{m,N+1}(i+1) to fill a block of N from its top value."""
    def __init__(self): self.t = {}
    def block(self, m, Nlo, Nhi, K, nats):
        width = K + (Nhi - Nlo)
        row = moments(m, Nhi, min(width, Nhi), nats)
        for N in range(Nhi, Nlo - 1, -1):
            self.t[m, N] = row
            if N > Nlo: row = [row[i] + row[i + 1] for i in range(len(row) - 1)]

def Phi_free_v(beta, mom, n, m, k):
    if m == 1: return arb(1) / comb(n, k)
    l = n - k; S = arb(0); row = mom.t[m, n - m]
    for a in range(max(1, m - l), min(k, m - 1) + 1):
        S += comb(k, a) * comb(l, m - a) * beta[a, m - a] * row[k - a]
    return S

def betas(D):
    """Gauss-Bonnet: v_{m-1}+v_{m-3}+... = 1/2 for the cone C_{a,b}, a+b=m, a,b>=1; v_{m-1}(m,a)=beta(a,b)."""
    beta = {(1, 1): arb(1) / 2}; mom = Mom()
    for mm in range(2, D + 1): mom.block(mm, 0, max(D - mm, 0), max(D - mm, 0), 220)
    for m in range(3, D + 1):
        for a in range(1, m):
            beta[a, m - a] = arb(1) / 2 - sum((Phi_free_v(beta, mom, m, mp, a) for mp in range(m - 2, 0, -2)), arb(0))
        s = sum((comb(m, a) * beta[a, m - a] for a in range(1, m)), arb(0))
        assert s.overlaps(arb(1)) and all(beta[a, m - a] > 0 for a in range(1, m))
        assert float(max(beta[a, m - a].rad() for a in range(1, m))) < 1e-60
    return beta

def main():
    ctx.prec = 420
    t0 = time.time()
    beta = betas(D)
    # rational upper bounds for beta(k,b)/beta(k-1,b+1)
    ratio = {}
    Theta = {}
    for m in range(2, D + 1):
        for k in range(2, m):
            r = beta[k, m - k] / beta[k - 1, m - k + 1]
            num = int(float(r) * 10**6) + 2
            assert arb(num) / 10**6 > r
            ratio[m, k] = num                     # in units 1e-6
        Theta[m] = max([ratio[m, k] for k in range(2, m)], default=0)
    NA = {m: max(50 * m, 8 * m * m + 2 * m, -(-(4 * m * Theta[m]) // 10**6) + m) for m in range(2, D + 1)}
    Nd = {d: max([NA[m] for m in range(2, d + 1) if (m - d) % 2 == 0], default=0) for d in range(1, D + 1)}
    print("Theta_m <=", {m: Theta[m] / 1e6 for m in Theta}); print("N(d) =", Nd)

    def interior(m, n, k):
        """(1-a/(k(k+1-a)))(1-b/(L(L+1-b))) (1+2/M)^2 > 1 for all a<=min(k,m-1), L=ceil(n/2)<=l; M >= n+c_m rational"""
        L = (n + 1) // 2
        Mn = 20000 * (n - m + 2) + 31416 * (m - 1); Md = 20000          # M = n-m+2+(m-1)*3.1416/2
        for a in range(1, min(k, m - 1) + 1):
            b = m - a
            if b >= L: return False
            x = k * (k + 1 - a); y = L * (L + 1 - b)
            if (x - a) * (y - b) * (Mn + 2 * Md) ** 2 <= x * y * Mn * Mn: return False
        return True
    def small(m, n, k):
        l = n - k
        for a in range(1, min(k, m - 1) + 1):
            b = m - a
            if b > l: continue
            if a == k:
                if (l + 1) * 10**6 < 4 * (b + 1) * ratio[m, k]: return False
            else:
                need = 4 if (a == k - 1 and k <= m - 1) else 2
                if (k - a) * (l + 1) < need * k * (k + b - 1): return False
        return True
    todo = {}
    for m in range(2, D + 1):
        Dtop = max(d for d in range(m, D + 1) if (d - m) % 2 == 0)
        for n in range(m + 2, Nd[Dtop]):
            half = n // 2; k1 = 2
            while k1 <= half and not interior(m, n, k1): k1 += 1        # condition is monotone in k from here on
            bad = {k for k in range(2, k1) if k <= half and not small(m, n, k)}
            if bad: todo[m, n] = bad
    print("criterion done %.0fs" % (time.time() - t0), flush=True)
    # (n,d,k) that must be computed
    jobs = {}
    for d in range(2, D + 1):
        for n in range(d + 2, Nd[d]):
            s = set()
            for m in range(2, d + 1):
                if (m - d) % 2 == 0: s |= todo.get((m, n), set())
            if s: jobs.setdefault(n, {})[d] = s
    ns = sorted(jobs); print("n to compute: %d, max %d; triples %d" % (len(ns), ns[-1], sum(len(s) for j in jobs.values() for s in j.values())), flush=True)
    count = 0; mins = {}
    hi = ns[-1]
    BL = 24
    while hi >= 4:
        lo = max(4, hi - BL + 1)
        rng = [n for n in range(lo, hi + 1) if n in jobs]
        if rng:
            ctx.prec = 420
            K = max(max(s) for n in rng for s in jobs[n].values()) + 1
            nats = 60 + max(lgamma(hi + 1) - lgamma(min(K, hi // 2) + 1) - lgamma(hi - min(K, hi // 2) + 1), 0) + 14 * log(hi) + 30
            ctx.prec = int(nats * 1.45) + 100 + int(BL)
            mom = Mom()
            for par in (0, 1):
                ds = [d for n in rng for d in jobs[n] if d % 2 == par]
                if not ds: continue
                for m in range(2, max(ds) + 1):
                    if m % 2 == par and hi - m >= 0:
                        mom.block(m, max(lo - m, 0), hi - m, K, nats)
            for n in rng:
                v = {}
                def V(m, k):
                    if (m, k) not in v: v[m, k] = Phi_free_v(beta, mom, n, m, k)
                    return v[m, k]
                for d, s in jobs[n].items():
                    for k in s:
                        q = [1 - 2 * sum((V(m, kk) for m in range(d, 0, -2)), arb(0)) if 1 <= kk <= n - 1 else arb(0) for kk in (k - 1, k, k + 1)]
                        assert all(x > 0 for x in q), (n, d, k, q)
                        conc = 2 * q[1] - q[0] - q[2]
                        g = q[1] ** 2 - q[0] * q[2]
                        if not g > 0: raise SystemExit("NOT CERTIFIED %s %s" % ((n, d, k), g))
                        count += 1
                        if not conc > 0: mins.setdefault(d, []).append((n, k))
        if hi % 10 < 1 or hi < 60 or True:
            if (ns[-1] - hi) % (BL * 10) == 0: print("  down to n=%d, %d certified, %.0fs" % (lo, count, time.time() - t0), flush=True)
        hi = lo - 1
    print("CERTIFIED: q_k^2 > q_{k-1} q_{k+1} for all d<=%d, d+2<=n<N(d), 2<=k<=n-2  (%d triples by ball arithmetic, rest by the criteria)" % (D, count))
    print("largest n with a computed triple where ordinary concavity is not certified:", {d: max(x)[0] for d, x in sorted(mins.items())})
    print("time %.0fs" % (time.time() - t0))
main()
