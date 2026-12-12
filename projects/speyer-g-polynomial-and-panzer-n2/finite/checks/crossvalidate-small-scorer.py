"""Cross-validate the bundled C++ cyclic-flat scorer against the bundled localization g-computer
on simple connected binary matroids (verification campaign, 2026-12).
argv: path-to-checks/verify-quadratic-penultimate-small.py scorer-binary outdir NMAX NRAND RMIN RMAX NMIN
Draws NRAND random simple connected binary matroids of rank in [RMIN, RMAX] on between NMIN and NMAX elements
(seed 7) and compares every coefficient printed by the scorer with g computed by torus localization."""
import sys, importlib.util, random, subprocess, itertools, time, os
spec = importlib.util.spec_from_file_location('vq', sys.argv[1]); vq = importlib.util.module_from_spec(spec); spec.loader.exec_module(vq)
SC, OUT, NMAX, NR = sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
RMIN, RMAX, NMIN = int(sys.argv[6]), int(sys.argv[7]), int(sys.argv[8])
def rankfun(cols):
    n = len(cols); rk = [0]*(1<<n)
    for S in range(1, 1<<n):
        basis = []
        for j in range(n):
            if S>>j & 1:
                v = cols[j]
                for b in basis: v = min(v, v ^ b)
                if v: basis.append(v)
        rk[S] = len(basis)
    return rk
def rank(cols):
    return rankfun(cols)[(1<<len(cols))-1]
random.seed(7)
groups = {}
# random simple binary matroids of full rank r, connected, n <= NMAX
tries = 0
while sum(len(v) for v in groups.values()) < NR and tries < 100000:
    tries += 1
    r = random.randint(RMIN, RMAX)
    if max(r+1, NMIN) > min(NMAX, 2**r-1): continue
    n = random.randint(max(r+1, NMIN), min(NMAX, 2**r-1))
    cols = random.sample(range(1, 2**r), n)
    rk = rankfun(cols)
    if rk[-1] != r or not vq.connected(n, rk): continue
    groups.setdefault((n, r), []).append((cols, rk))
fails = 0; tested = 0; t0 = time.time()
for (n, r), L in sorted(groups.items()):
    fn = os.path.join(OUT, f'x-{n}-{r}.txt')
    with open(fn, 'w') as f:
        for cols, _ in L: f.write(' '.join(map(str, cols)) + '\n')
    res = subprocess.run([SC, str(n), str(r), fn, 'print'], capture_output=True, text=True)
    lines = [l.split() for l in res.stdout.strip().split('\n') if l.strip()]
    assert len(lines) == len(L), (n, r, res.stderr)
    d = min(r, n - r)
    for (cols, rk), line in zip(L, lines):
        sc = [int(x) for x in line][:d]
        g = vq.g_poly(n, rk); gl = [vq.cf(g, i) for i in range(1, d+1)]
        tested += 1
        if sc != gl or any(vq.cf(g, i) for i in range(d+1, n+1)) or vq.cf(g, 0):
            fails += 1; print('MISMATCH', n, r, cols, sc, g)
print(f'tested {tested} matroids in {len(groups)} (n,r) groups; mismatches {fails}; {time.time()-t0:.0f}s')
print('groups', sorted((k, len(v)) for k, v in groups.items()))
sys.exit(1 if fails else 0)
