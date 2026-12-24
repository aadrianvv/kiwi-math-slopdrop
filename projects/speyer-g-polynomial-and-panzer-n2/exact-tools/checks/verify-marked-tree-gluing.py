"""SANITY-ONLY replay for structured-abstract/marked-tree-gluing.md (verification campaign, 2026-12).

For every pair of connected matroids A, B (at least two elements, |A|+|B|-2 <= 8 and each on at most NMAX
elements), every port p of A and q of B, it checks g(A (+)_2 B) = g_A g_B / t, and for every unglued mark e
of A such that e is neither loop nor coloop and A minus e, A/e have no loops or coloops (a stronger filter than
the note's port hypothesis), it checks Delta_e(A (+)_2 B) = Delta_e(A) g_B / t.  g is computed by the
localization code of ../../checks/verify-quadratic-penultimate-small.py.
Usage: python3 verify-marked-tree-gluing.py [NMAX]  (default 5, about 75 s; NMAX = 6 takes about 4 min)."""
import sys, importlib.util, time, os
spec = importlib.util.spec_from_file_location('vq', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'checks', 'verify-quadratic-penultimate-small.py')); vq = importlib.util.module_from_spec(spec); spec.loader.exec_module(vq)
g = vq.g_poly; pc = vq.pc
def two_sum(nA, rA, p, nB, rB, q):
    ea = [x for x in range(nA) if x != p]; eb = [x for x in range(nB) if x != q]
    n = len(ea) + len(eb); out = [0] * (1 << n)
    for S in range(1 << n):
        X = 0; Y = 0
        for i, x in enumerate(ea):
            if (S >> i) & 1: X |= 1 << x
        for j, y in enumerate(eb):
            if (S >> (len(ea) + j)) & 1: Y |= 1 << y
        out[S] = min(rA[X] + rB[Y], rA[X | 1 << p] + rB[Y | 1 << q] - 1)
    return n, out, ea
def norm(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a
def sub(a, b):
    m = max(len(a), len(b)); return [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(m)]
def mul(a, b):
    o = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): o[i + j] += x * y
    return o
def delta(n, rk, e):
    return sub(sub(g(n, rk), g(*vq.delete(n, rk, e))), g(*vq.contract(n, rk, e)))
nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 5; allm = vq.all_matroids(nmax)
conn = [(k, x) for k, l in allm.items() for x in l if k >= 2 and vq.connected(k, x)]
cnt = fail = absfail = 0; t0 = time.time()
for nA, rA in conn:
    for nB, rB in conn:
        if nA + nB - 2 > 8: continue
        T_abs_ok = None
        for p in range(nA):
            for q in range(nB):
                nT, rT, ea = two_sum(nA, rA, p, nB, rB, q)
                gt = norm(g(nT, rT)); pred = norm(mul(g(nA, rA), g(nB, rB))[1:])
                if gt != pred: absfail += 1
                for i, e in enumerate(ea):
                    D, C = vq.delete(nA, rA, e), vq.contract(nA, rA, e)
                    pD = p - (p > e)
                    if vq.loops(*D) or vq.coloops(*D) or vq.loops(*C) or vq.coloops(*C): continue
                    if pD in vq.loops(*D) or pD in vq.coloops(*D) or pD in vq.loops(*C) or pD in vq.coloops(*C): continue
                    # e neither loop nor coloop holds since D, C have no loops/coloops? check e itself:
                    if rA[1 << e] == 0 or e in vq.coloops(nA, rA): continue
                    lhs = norm(delta(nT, rT, i)); rhs = norm(mul(delta(nA, rA, e), g(nB, rB))[1:])
                    cnt += 1
                    if lhs != rhs: fail += 1; print('FAIL', nA, nB, p, q, e, lhs, rhs)
print('pairs (A,B,p,q,e) checked', cnt, 'fails', fail, 'absolute 2-sum fails', absfail, round(time.time() - t0, 1), 's')
print('ALL CHECKS PASSED' if fail + absfail == 0 else 'FAILURES')
sys.exit(1 if fail + absfail else 0)
