"""Floating/high precision sanity check of every inequality used in PROOF.md on actual polynomials (not part of the proof).
  python sanity_lemmas.py d1 d2 ..."""
import sys, math
from flint import fmpz_poly, arb, ctx, fmpq
import verify_scalar as V
ctx.prec = 200
def run(d):
    # scaled: B(x) = prod (x - 2j), x = 2s, integer polynomial
    P = fmpz_poly([1])
    for j in range(d): P *= fmpz_poly([(d - 1) - 2*j, 1])
    worst = dict(M_over_P=9e99, chord=9e99, gain=9e99, lam=9e99, ident=0.0)
    for r in range(1, d - 4):
        P = P.derivative()
        if (d - r) % 2 == 0: continue
        g = fmpz_poly(P)
        c = g.content(); g = fmpz_poly([int(t)//int(c) for t in g.coeffs()])
        ctx.prec = 60 + 12*d
        k = d - r
        Q = lambda s: g(arb(2*s) if not isinstance(s, arb) else 2*s)
        # zeros by sign changes on a fine grid from the top + bisection
        step = 1/16; s = (d - 1)/2; pr = Q(s); z = []
        while len(z) < 3 and s > -step:
            s2 = s - step; v = Q(s2)
            if (v > 0) != (pr > 0) or v == 0:
                lo, hi = arb(s2), arb(s); fl = v > 0
                if v == 0: z.append(s2); s = s2 - step/4; pr = Q(s); continue
                for _ in range(45):
                    m = (lo + hi)/2; m = arb(m.mid())
                    if (Q(m) > 0) == fl: lo = m
                    else: hi = m
                z.append(float(lo))
            s = s2; pr = v
        l1, l2, l3 = z[0], z[1], max(z[2], 0.0) if len(z) > 2 else 0.0
        def peak(a, b):
            for _ in range(80):
                x = a + (b - a)/3; y = b - (b - a)/3
                if abs(Q(x)) < abs(Q(y)): a = x
                else: b = y
            return a
        mu1, mu2 = peak(l2, l1), peak(l3, l2)
        m1, m2 = abs(Q(mu1)), abs(Q(mu2)); L2 = float(V.lam2_low(d, k))
        rho = r/d; y = math.exp(-float(V.x_upper(arb(r)/d)))
        off = ((d - 1)/2) % 1; S = [off + i for i in range(int((d - 1)/2 - off) + 1)]
        q = {s: Q(s) for s in S}
        M = max(-q[s] for s in S if l2 < s < l1); pos = [q[s] for s in S if s < l2 and q[s] > 0]
        L = math.log((d/2 + l2)/(d/2 - l2)); G = math.exp(float(V.lnG(arb(L))))
        worst['chord'] = min(worst['chord'], float(M/m1)/y)
        worst['gain'] = min(worst['gain'], float(m1/m2)/G)
        worst['lam'] = min(worst['lam'], l2 - L2)
        if pos: worst['M_over_P'] = min(worst['M_over_P'], float(M/max(pos)))
        # identity at a random-ish point
        a = (d + 1)/2; s0 = l2*0.77; I = g.integral() if hasattr(g, 'integral') else None
        if I is None:
            cs = [int(t) for t in g.coeffs()]
            F = lambda s: sum(arb(ci)*(2*arb(s))**(i + 1)/(2*(i + 1)) for i, ci in enumerate(cs))
        else: F = lambda s: I(2*arb(s))/2
        lhs = (a + arb(s0))*Q(arb(s0)) + (a - arb(s0) - 1)*Q(arb(s0) + 1); rhs = r*(F(arb(s0) + 1) - F(s0))
        worst['ident'] = max(worst['ident'], abs(float((lhs - rhs)/(d*m1))))
    print(d, {k: (round(v, 4) if v > 1e-6 else v) for k, v in worst.items()}, flush=True)
for d in map(int, sys.argv[1:]): run(d)
