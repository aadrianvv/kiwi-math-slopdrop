"""Floating-point sanity checks for PROOF.md (evidence, not part of the proof).
Builds the actual points of Theorems 1 and 2 and checks dimensions and all distances.
usage: python check_float.py"""
import numpy as np, itertools, random
rng = random.Random(1)

def chars(n):                      # characters of Z_n as pairs {m,-m}
    return [(m,) if 2*m == n else (m, n-m) for m in range(1, n//2+1)]

def partition(n, a, order=None):   # symmetric sets S_j of sizes a_j in Z_n \ 0 ; at most one odd a_j
    c = chars(n); real = [x for x in c if len(x) == 1]; pairs = [x for x in c if len(x) == 2]
    if order is None: rng.shuffle(pairs)
    S = []
    for x in a:
        s = []
        if x % 2: s += list(real.pop())
        while len(s) < x: s += list(pairs.pop())
        S.append(s)
    assert not real and not pairs
    return S

def solve(n, S, beta, tol=1e-14):  # complementarity fixed point v = max(0,(1-H(v))/beta), damped
    v = np.ones(n); v[0] = 0
    for _ in range(20000):
        tot = np.zeros(n); V = []
        for s in S:
            m = np.zeros(n); m[s] = v[s]; U = m.sum(); V.append(U)
            if U > 0: tot += np.fft.ifft(U*(1-np.maximum(0, 1-np.fft.fft(m).real/U)**beta)).real
        new = np.maximum(0, v+(1-tot)/beta); new[0] = 0   # (1-H)/beta = v+(1-total)/beta
        d = abs(new-v).max(); v = .5*v+.5*new
        if d < tol: break
    return v, np.array(V), d

def points(a, p):
    """d+1 points in the l_p sum, following Theorems 1, 2. Returns list of coordinate arrays."""
    beta = p/2; N = sum(a)+1; odd = [i for i, x in enumerate(a) if x % 2]
    assert len(odd) <= 2
    b = list(a); extra = (len(odd) == 2)
    if extra: b[odd[0]] -= 1
    n = N-1 if extra else N
    S = partition(n, b); v, V, d = solve(n, S, beta)
    X = []; g = np.arange(n)
    for j, s in enumerate(S):
        alpha = (V[j]/n)**(1/beta); cols = []
        for m in s:
            t = alpha*v[m]/V[j]
            if 2*m == n: cols.append(np.sqrt(t/2)*(-1.0)**g)
            elif m < n-m: cols += [np.sqrt(t)*np.cos(2*np.pi*m*g/n), np.sqrt(t)*np.sin(2*np.pi*m*g/n)]
        X.append(np.array(cols).T.reshape(n, len(s)))
    if extra:
        i = odd[0]; R = [np.sqrt((V[j]/n)**(1/beta)/2) for j in range(len(a))]
        rest = 1-sum(R[j]**p for j in range(len(a)) if j != i)
        z2 = rest**(2/p)-R[i]**2; assert z2 > 0, "extra point"
        X = [np.vstack([x, np.zeros((1, x.shape[1]))]) for x in X]
        X[i] = np.hstack([X[i], np.zeros((N, 1))]); X[i][-1, -1] = np.sqrt(z2)
    return X, v[1:].min()

def check(a, p):
    X, vm = points(a, p); N = sum(a)+1
    assert [x.shape for x in X] == [(N, c) for c in a]
    D = sum(np.sqrt(((x[:, None]-x[None])**2).sum(-1))**p for x in X)
    return abs(D+np.eye(N)-1).max(), vm

if __name__ == "__main__":
    w = 0; c = 0; vm = 9
    for a in range(1, 15):
        for b in range(a, 26):
            for p in (1, 1.2, 1.5, 1.9):
                e, u = check((a, b), p); w = max(w, e); vm = min(vm, u); c += 1
    print("two summands:", c, "cases, worst distance error", w, "smallest weight v", vm)
    for ab in ((28, 40), (29, 39), (45, 46), (31, 113), (3, 200)): print(ab, check(ab, 1))
    w = 0; c = 0
    for a in itertools.combinations_with_replacement(range(1, 10), 3):
        if sum(x % 2 for x in a) > 2: continue
        for p in (4/3, 1.6):
            w = max(w, check(a, p)[0]); c += 1
    print("three summands, p >= 4/3:", c, "cases, worst error", w)
    w = 0; c = 0; bad = 0
    for a in itertools.combinations_with_replacement(range(1, 13), 3):
        if sum(x % 2 for x in a) > 2: continue
        e = check(a, 1)[0]; c += 1; w = max(w, e if e < 1e-6 else 0); bad += e >= 1e-6
    print("three summands, p = 1, one random partition each:", c, "cases,", bad, "failed, worst error of the others", w)
