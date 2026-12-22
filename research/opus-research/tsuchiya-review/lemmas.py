"""Independent numerical test (certified root isolation + 300..-bit balls) of every lemma of PROOF.md on the actual polynomials.
  python lemmas.py d r-stride [d r-stride ...]"""
import sys, math
from flint import arb, acb, arb_series, acb_series, fmpz_poly, ctx, fmpq
def Apoly(d):                 # prod (x - (2j-(d-1))), x = 2s
    p = fmpz_poly([1])
    for j in range(d): p *= fmpz_poly([d - 1 - 2*j, 1])
    return p
def run(d, stride, off=0):
    W = {}
    def low(n, v, r):
        v = float(v)
        if n not in W or v < W[n][0]: W[n] = (v, r)
    ctx.prec = 300 + 20*d
    a = arb(d + 1)/2; pi = arb.pi()
    A = Apoly(d)
    # phase data on a grid of s: Taylor coefficients of e^{i pi t} h(s+t)
    R = d; grid = [arb(j)*(a - arb(1)/50)/24 for j in range(25)]
    ctx.cap = R + 2
    prev = None
    for s in grid:
        t1 = arb_series([a + s, 1]); t2 = arb_series([a - s, -1])
        h = t1.gamma()*t2.gamma()
        # multiply with exp(i pi t): real and imaginary part
        co = arb_series([0, pi]).cos(); si = arb_series([0, pi]).sin()
        re = h*co; im = h*si; h0 = h[0]
        cur = []
        for r in range(0, R + 1):
            x, y = re[r], im[r]; X, Y = re[r+1], im[r+1]; n2 = x*x + y*y
            om = (r + 1)*(Y*x - X*y)/n2
            cur.append((n2.sqrt()/h0))
            if r >= 1:
                assert bool(om > 0) and bool(om < pi), ("Theorem1", d, r)
                low("omega>0", om, r); low("pi-omega", pi - om, r)
                if prev is not None:
                    assert bool(cur[r] >= prev[r]), ("Theorem2", d, r, s)
                    low("Thm2 growth", (cur[r]/prev[r]).log(), r)
        prev = cur
    ctx.cap = 10
    F = A
    prevp = None
    for r in range(1, d - 4):
        prevp = F                      # derivative of order r-1 in x
        F = F.derivative()
        if (d - r) % 2 == 0 or ((r - 1) % stride and r != d - 5 and r != d - 6): continue
        k = d - r; q = (k - 1)//2; rho = arb(r)/d
        roots = F.complex_roots()
        z = sorted([(rt.real/2) for rt, m in roots if float(rt.real) > 1e-9], key=float, reverse=True)
        assert len(z) == q and all(m == 1 for _, m in roots) and all(bool(rt.imag == 0) or bool(abs(rt.imag) < arb(2)**(-100)) for rt, _ in roots), (len(z), q)
        lam = z + [arb(0)]
        for x, y in zip(lam, lam[1:]): low("spacing-1", x - y - 1, r)
        nrm = 1/abs(F(arb(d - 1)))        # scale: values stay inside double range for the max/sort keys
        Q = lambda s: F(2*s)*nrm
        G1 = F.derivative()
        def peak(lo, hi):              # zero of F' in (lo,hi): bisection on sign of derivative
            lo, hi = arb(lo.mid()), arb(hi.mid()); sg = bool(G1(2*(lo + (hi - lo)/2**40)) > 0)
            for _ in range(120):
                m = arb(((lo + hi)/2).mid())
                if bool(G1(2*m) > 0) == sg: lo = m
                else: hi = m
            return lo
        mus = [peak(lam[j+1], lam[j]) for j in range(q)]; ms = [abs(Q(m)) for m in mus]
        assert all(math.isfinite(float(m)) and float(m) > 0 for m in ms)
        low("m_j/m_{j+1}", min(float(ms[j]/ms[j+1]) for j in range(q - 1)), r)
        # chord: solve phi(x)=rho
        lo, hi = arb(0), arb(80)
        for _ in range(150):
            m = arb(((lo + hi)/2).mid())
            if bool(m/m.expm1() > rho): lo = m
            else: hi = m
        yr = (-hi).exp(); w = (1 - yr)/hi
        S = [arb(2*i - d + 1)/2 for i in range(d//2, d)]
        v = [Q(s) for s in S]
        inl1 = [abs(v[i]) for i, s in enumerate(S) if bool(s > lam[1]) and bool(s < lam[0])]
        M = max(inl1, key=float)
        assert bool(M >= yr*ms[0]), ("Lemma3", d, r)
        low("chord M/(y m1)", M/(yr*ms[0]), r)
        l2 = lam[1]; eL = (arb(d)/2 + l2)/(arb(d)/2 - l2); L = eL.log()
        # G by direct minimisation over a grid + formula
        G = (1 + (L/pi)**2).sqrt()*(L/2 + L/pi*(pi/L).atan()).exp()
        gm = min(float((L*(arb(1)/2 + arb(j)/400)).exp()/(pi*j/400).sin()) for j in range(1, 201))
        low("G grid/formula-1", gm/float(G) - 1, r)
        assert bool(ms[0] >= G*ms[1]), ("Lemma4", d, r)
        low("gain m1/(G m2)", ms[0]/(G*ms[1]), r)
        # P and lobe classification by sign
        pos = [(abs(v[i]), s) for i, s in enumerate(S) if bool(s < l2) and bool(v[i] > 0)]
        P = max([p for p, _ in pos], key=float, default=arb(0))
        if bool(P > 0): low("M/P", M/P, r)
        for p, u in pos:
            if bool(u > lam[2]):
                if bool(u + 1 <= l2): low("lobe2 deep 2rho m2/p", 2*rho*ms[1]/p, r)
                else: low("lobe2 edge slack", ((a - u - 1)*M + r*ms[1])/((a + u)*p), r)
            else:
                low("lobe>=4", ms[0]/(p*eL*(arb(d)/2 + l2 - 1)/(arb(d)/2 - l2 + 1)), r)
        # identity (2.1) exactly at rational points; F_prev integral.  Q_true = 2^r F(2s)/r!, A^{(r-1)}/... = 2^{r-1} prevp
        for num in (1, 7, 2*d//3):
            x = fmpq(num, 3)
            ex = fmpq(d + 1, 2) + x; ey = fmpq(d + 1, 2) - x - 1
            lhs = ex*2*F(2*x) + ey*2*F(2*x + 2); rhs = r*(prevp(2*x + 2) - prevp(2*x))
            assert lhs == rhs, ("identity", d, r)
        # power sums and lower bound for lambda_2
        p2 = arb(k*(k - 1)*(d + 1))/12
        p4 = arb((d + 1)*k*(k - 1)*(5*(d + 1)*(4*k - 6) - 2*(k - 2)*(k - 3)))/1440
        e2 = abs(2*sum(x*x for x in z)/p2 - 1); e4 = abs(2*sum(x**4 for x in z)/p4 - 1)
        assert bool(e2 < 1e-20) and bool(e4 < 1e-20), ("powersum", float(e2), float(e4))
        assert bool(p4 <= arb((d + 1)**2*k*(k - 1)*(2*k - 3))/144)
        U = min((a - 1)**2, (p4/2).sqrt(), key=float); Nn = q - 1
        assert bool(z[0]**2 <= U), "U"
        rad = (p2/2 - U)/Nn - arb(Nn*Nn - 1)/12
        if bool(rad > 0): low("lam2-bound(6.1)", z[1] - arb(Nn - 1)/2 - rad.sqrt(), r)
        low("lam2-(k-3)/2", z[1] - arb(k - 3)/2, r)
        low("lam1 room", a - 1 - z[0], r)
    print("d=%d stride=%d" % (d, stride))
    for n in W: print("   %-24s min %.6g  at r=%d" % (n, *W[n]), flush=True)
a = list(map(int, sys.argv[1:]))
for d, s in zip(a[::2], a[1::2]): run(d, s)
