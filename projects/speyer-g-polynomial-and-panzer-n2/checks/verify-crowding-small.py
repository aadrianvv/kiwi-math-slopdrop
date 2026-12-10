#!/usr/bin/env python3
"""SANITY-ONLY replay for proofs/crowding.md and proofs/top-excess-two.md (entry P2k,
verification campaign 2026-12).  Standard library only.

Reuses the matroid enumeration and the localization computation of g_M from the bundled
verify-quadratic-penultimate-small.py (loaded as a module from this directory) and checks:

 (a) crowding vanishing in every degree: for every loopless, coloopless matroid on <= NMAX
     elements and every 1 <= i <= min(r, c), if some A has |A| - 2 r(A) > c - i, or
     = c - i with A not a union of connected components, then g_i(M) = 0;
     and the dual-invariance identity crowd_{M*}(E - A) = crowd_M(A) + r - c;
 (b) the size-excess-two formula: for connected M of rank r on n = 2r + 2 elements,
     omega(M) = 0 unless D = D(M,M) is connected of rank 2r - 1, and otherwise
     omega(M) = (1/8) sum_{P: d_P >= 3} (d_P - 1) over points of the simplification of D*.
Usage: python3 -I checks/verify-crowding-small.py [NMAX]   (default 7)."""
import importlib.util
import os
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location(
    "vqp", os.path.join(HERE, "verify-quadratic-penultimate-small.py"))
V = importlib.util.module_from_spec(spec)
spec.loader.exec_module(V)

FAILS = []
STATS = {}


def note(k):
    STATS[k] = STATS.get(k, 0) + 1


def fail(msg):
    FAILS.append(msg)
    print("FAIL", msg, flush=True)


def is_union_of_components(n, rk, A):
    full = (1 << n) - 1
    return rk[A] + rk[full & ~A] == rk[full]


def check_crowding(n, rk, tag):
    if n == 0 or V.loops(n, rk) or V.coloops(n, rk):
        return
    full = (1 << n) - 1
    r = rk[full]
    c = n - r
    g = V.g_poly(n, rk)
    rkd = V.dual(n, rk)[1]
    for A in range(1 << n):
        cr = V.pc(A) - 2 * rk[A]
        crd = V.pc(full & ~A) - 2 * rkd[full & ~A]
        if crd != cr + r - c:
            fail(("dual crowding", tag, A))
    for i in range(1, min(r, c) + 1):
        forced = False
        for A in range(1 << n):
            cr = V.pc(A) - 2 * rk[A]
            if cr > c - i or (cr == c - i and not is_union_of_components(n, rk, A)):
                forced = True
                break
        if forced:
            note("crowding certificate present: g_i = 0 checked")
            if V.cf(g, i) != 0:
                fail(("crowding", tag, i, g))
        else:
            note("no certificate (no claim)")


def dilworth_rank(n, rk):
    """Rank function of D(M,M): X independent iff |Y| <= 2 r(Y) - 1 for all nonempty Y <= X."""
    ind = [False] * (1 << n)
    ind[0] = True
    for X in range(1, 1 << n):
        ok = V.pc(X) <= 2 * rk[X] - 1
        if ok:
            for e in range(n):
                if (X >> e) & 1 and not ind[X & ~(1 << e)]:
                    ok = False
                    break
        ind[X] = ok
    rD = [0] * (1 << n)
    for X in range(1 << n):
        if ind[X]:
            rD[X] = V.pc(X)
        else:
            rD[X] = max(rD[X & ~(1 << e)] for e in range(n) if (X >> e) & 1)
    return rD


def check_excess_two(n, rk, tag):
    full = (1 << n) - 1
    r = rk[full]
    if n != 2 * r + 2 or r < 1 or not V.connected(n, rk):
        return
    om = V.omega(n, rk)
    rD = dilworth_rank(n, rk)
    if rD[full] != 2 * r - 1 or not V.connected(n, rD):
        note("excess two: D deficient or disconnected")
        if om != 0:
            fail(("excess-two vanishing", tag, om))
        return
    L = V.dual(n, rD)[1]  # rank three
    assert L[full] == 3
    # points = rank-one flats of L (loops of L would be coloops of D; D connected => none)
    fl = V.flats(n, L)
    pts = [F for F in fl if L[F] == 1]
    lines = [F for F in fl if L[F] == 2]
    tot = Fraction(0)
    for P_ in pts:
        dP = sum(1 for l in lines if (l & P_) == P_)
        if dP >= 3:
            tot += Fraction(dP - 1, 8)
    note("excess two: Dilworth-plane formula compared")
    if tot != om:
        fail(("excess-two formula", tag, om, tot))


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    t0 = time.time()
    levels = V.all_matroids(nmax)
    counts = [len(levels[k]) for k in range(nmax + 1)]
    print("matroid counts n=0..%d:" % nmax, counts, flush=True)
    for n in range(nmax + 1):
        for idx, rk in enumerate(levels[n]):
            check_crowding(n, rk, (n, idx))
            check_excess_two(n, rk, (n, idx))
        print("n=%d done (%.0fs)" % (n, time.time() - t0), flush=True)
    for k in sorted(STATS):
        print("  %-60s %d" % (k, STATS[k]))
    print("failures:", len(FAILS))
    print("ALL CHECKS PASSED" if not FAILS else "SOME CHECKS FAILED")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
