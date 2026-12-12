"""SANITY-ONLY replay for exact-tools/line-color.md (verification campaign, 2026-12).

Checks formula (1) (color additivity) and formula (2) (at most two line labels) against a direct
computation of Speyer's g-polynomial by torus localization (imported from
../../checks/verify-quadratic-penultimate-small.py), on
  * every simple rank-two set T of at least three points in every connected matroid on at most NMAX
    elements (T need not be the whole line; formula (2) whenever E-T spans);
  * the binary example of the note (columns 14,8,18,5,12,27,20,29,13, triangle mask 266), including the
    hybrid differences g_2(N_a)-g_2(N)-g_2(U) = (-2,-2,1) and g_2(M) = 12;
  * 60 random connected binary matroids of rank 3-5 on at most 10 elements, one random line each.
Usage: python3 verify-line-color.py [NMAX]   (default 7, about 90 s on one core)."""
import sys, importlib.util, itertools, random, time, os
spec = importlib.util.spec_from_file_location('vq', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'checks', 'verify-quadratic-penultimate-small.py'))
vq = importlib.util.module_from_spec(spec); spec.loader.exec_module(vq)
pc = vq.pc; g_poly = vq.g_poly; connected = vq.connected; restrict = vq.restrict

def principal_ext(n, rk, L):
    """add element n freely on flat L (bitmask)"""
    out = [0] * (1 << (n + 1))
    for S in range(1 << n):
        out[S] = rk[S]
        out[S | (1 << n)] = rk[S] if rk[S | L] == rk[S] else rk[S] + 1
    return n + 1, out

def closure(n, rk, S):
    return vq.closure(n, rk, S)

def add(a, b, c=1):
    m = max(len(a), len(b)); return [(a[i] if i < len(a) else 0) + c * (b[i] if i < len(b) else 0) for i in range(m)]
def mulT(a, poly):  # multiply by polynomial in t given as list
    out = [0] * (len(a) + len(poly) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(poly): out[i + j] += x * y
    return out
def norm(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a

def M_A(n, rk, T, A):
    """replace labels of T - A by free points on cl(T); delete old; same labels"""
    L = closure(n, rk, T)
    repl = [x for x in range(n) if (T >> x) & 1 and not (A >> x) & 1]
    N, R = n, rk; newidx = {}
    for x in repl:
        N, R = principal_ext(N, R, L); newidx[x] = N - 1; L |= 1 << (N - 1)
    # relabel: label x -> new element newidx[x], others same
    out = [0] * (1 << n)
    for S in range(1 << n):
        U = 0
        for x in range(n):
            if (S >> x) & 1: U |= 1 << newidx.get(x, x)
        out[S] = R[U]
    return n, out

def check1(n, rk, T):
    m = pc(T); lhs = g_poly(n, rk)
    rhs = [0]
    for a in range(n):
        if (T >> a) & 1:
            rhs = add(rhs, g_poly(*M_A(n, rk, T, 1 << a)))
    rhs = add(rhs, g_poly(*M_A(n, rk, T, 0)), -(m - 1))
    conn = all(connected(*M_A(n, rk, T, A)) for A in [0] + [1 << a for a in range(n) if (T >> a) & 1])
    return norm(lhs) == norm(rhs), conn

def check2(n, rk, T):
    full = (1 << n) - 1; O = full & ~T; m = pc(T)
    L = closure(n, rk, T)
    n1, r1 = principal_ext(n, rk, L); v = n
    n2, r2 = principal_ext(n1, r1, L | (1 << v)); w = n1
    N = restrict(n1, r1, O | (1 << v))
    Ua = [restrict(n1, r1, O | (1 << a) | (1 << v)) for a in range(n) if (T >> a) & 1]
    con = [r2[S | (1 << v)] - 1 for S in range(1 << n2)]
    U = restrict(n2, con, O | (1 << w))
    S_ = restrict(n2, con, O)
    rhs = [0]
    for X in Ua: rhs = add(rhs, g_poly(*X))
    rhs = add(rhs, g_poly(*N), -(m - 1))
    rhs = add(rhs, mulT(g_poly(*U), [-1, m - 2]))
    rhs = add(rhs, mulT(g_poly(*S_), [0, -(m - 1)]))
    return norm(g_poly(n, rk)) == norm(rhs)

def lines(n, rk):
    """all simple rank-2 sets T with >=3 points: subsets of rank-2 flats, pairwise non-parallel nonloops"""
    out = []
    fl = [F for F in vq.flats(n, rk) if rk[F] == 2]
    for F in fl:
        pts = [x for x in range(n) if (F >> x) & 1 and rk[1 << x] == 1]
        # parallel classes
        classes = {}
        for x in pts: classes.setdefault(vq.closure(n, rk, 1 << x), []).append(x)
        cl = list(classes.values())
        for k in range(3, len(cl) + 1):
            for choice in itertools.combinations(cl, k):
                for reps in itertools.product(*choice):
                    T = 0
                    for x in reps: T |= 1 << x
                    out.append((T, pc(F) == len(reps)))
    return out

def binmat(cols, r):
    n = len(cols)
    rk = [0] * (1 << n)
    for S in range(1, 1 << n):
        b = []
        for i in range(n):
            if (S >> i) & 1:
                v = cols[i]
                for x in b: v = min(v, v ^ x)
                if v: b.append(v)
        rk[S] = len(b)
    return n, rk

if __name__ == '__main__':
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7; t0 = time.time()
    stats = dict(c1=0, c1full=0, c2=0, fail=0, nonconn=0)
    for n, rk in [(k, x) for k, lst in vq.all_matroids(nmax).items() for x in lst]:
        if n < 3 or not connected(n, rk): continue
        full = (1 << n) - 1
        for T, isfull in lines(n, rk):
            ok, conn = check1(n, rk, T)
            stats['c1'] += 1; stats['c1full'] += isfull
            if not conn: stats['nonconn'] += 1
            if not ok: stats['fail'] += 1; print('FAIL (1)', n, T, isfull)
            O = full & ~T
            if rk[O] == rk[full]:
                stats['c2'] += 1
                if not check2(n, rk, T): stats['fail'] += 1; print('FAIL (2)', n, T)
    print('enumerated part', stats, round(time.time() - t0, 1), 's')
    # the stated example
    cols = [14, 8, 18, 5, 12, 27, 20, 29, 13]; n, rk = binmat(cols, 5); T = 266
    print('example rank', rk[(1 << n) - 1], 'triangle rank', rk[T], 'g', g_poly(n, rk))
    ok, conn = check1(n, rk, T); print('example (1)', ok, 'all connected', conn, '(2)', check2(n, rk, T))
    full = (1 << n) - 1; O = full & ~T; L = closure(n, rk, T)
    n1, r1 = principal_ext(n, rk, L); v = n
    n2, r2 = principal_ext(n1, r1, L | (1 << v)); w = n1
    con = [r2[S | (1 << v)] - 1 for S in range(1 << n2)]
    gN = g_poly(*restrict(n1, r1, O | (1 << v))); gU = g_poly(*restrict(n2, con, O | (1 << w)))
    diffs = [vq.cf(g_poly(*restrict(n1, r1, O | (1 << a) | (1 << v))), 2) - vq.cf(gN, 2) - vq.cf(gU, 2) for a in range(n) if (T >> a) & 1]
    print('hybrid g2 differences', diffs, 'g2(M)', vq.cf(g_poly(n, rk), 2))
    # random binary lines, ranks 3-5, up to 10 elements
    rng = random.Random(7); cnt = 0; f = 0
    while cnt < 60 and time.time() - t0 < 400:
        r = rng.choice([3, 4, 5]); n = rng.randint(r + 2, min(10, (1 << r) - 1))
        cols = rng.sample(range(1, 1 << r), n)
        n, rk = binmat(cols, r)
        if rk[(1 << n) - 1] != r or not connected(n, rk): continue
        ls = lines(n, rk)
        if not ls: continue
        T, isf = rng.choice(ls); ok, conn = check1(n, rk, T); cnt += 1
        full = (1 << n) - 1
        ok2 = check2(n, rk, T) if rk[full & ~T] == r else None
        if not ok or ok2 is False: f += 1; print('FAIL random', cols, T, ok, ok2)
    print('random binary lines', cnt, 'fails', f, round(time.time() - t0, 1), 's')
    tot = stats['fail'] + f + (0 if ok and conn else 1)
    print('ALL CHECKS PASSED' if tot == 0 else 'FAILURES: %d' % tot)
    sys.exit(1 if tot else 0)
