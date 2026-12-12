#!/usr/bin/env python3
"""SANITY-ONLY replay for entry P2e (verification campaign 2026-12): proofs/clone-recursion.md,
proofs/terminal-corank.md and proofs/ordinary-flat.md.  Standard library only.

Reuses the matroid enumeration and the localization computation of g_M from the bundled
verify-quadratic-penultimate-small.py (loaded as a module from this directory) and checks,
on every matroid with at most NMAX elements (all isomorphism classes):

 (a) clone recursion (1) of clone-recursion.md for every block T of >= 2 pairwise clones
     (every subset of size >= 2 of every clonal class), including the direct-sum case d = a,
     and the specialization (2) for every independent clone pair with spanning complement;
 (b) the local block factors of terminal-corank.md: for every matroid A on s >= 2 elements,
       sum_b t^b deg( c_{s-1-b}(S_A^*) c_b(Q_A) ) = beta(A) t^{c-1} (1+t)  if A is loopless and coloopless,
                                                  = 0                      otherwise
     (nonterminal block), and for every coloopless A on s >= 1 elements
       sum_b t^b deg( c_{s-1-b}(S_A^*) e_b(q'_A) ) = (-t)^{c-1}            (terminal block),
     where c = |A| - r(A) and q'_A omits the hyperplane root;
 (c) the all-flat convolution of ordinary-flat.md for every connected M on >= 2 elements and
     every mark p, and its point-weighted average.
None of this is used by the proofs; it only tests them.
Usage: python3 -I checks/verify-clone-terminal-flat-small.py [NMAX]   (default 7)."""
import importlib.util
import itertools
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location(
    "vqp", os.path.join(HERE, "verify-quadratic-penultimate-small.py"))
V = importlib.util.module_from_spec(spec)
spec.loader.exec_module(V)

FAILS = []
STATS = {}


def note(k, v=1):
    STATS[k] = STATS.get(k, 0) + v


def fail(msg):
    FAILS.append(msg)
    print('FAIL', msg, flush=True)


# ------------------------------------------------------------- polynomials (lists, low degree first)
def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def padd(*ps):
    out = [0] * max(len(p) for p in ps)
    for p in ps:
        for i, c in enumerate(p):
            out[i] += c
    return trim(out)


def pmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def pscale(c, p):
    return trim([c * x for x in p])


def divt(p):
    assert p[0] == 0, p
    return trim(p[1:]) if len(p) > 1 else [0]


def shift_neg(p):
    """p(-1-t)"""
    out = [0]
    base = [1]
    for c in p:
        out = padd(out, pscale(c, base))
        base = pmul(base, [-1, -1])
    return out


def g(n, rk):
    return trim(V.g_poly(n, rk))


def uniform(r, m):
    return m, [min(r, V.pc(S)) for S in range(1 << m)]


def keep(n, rk, contract_mask, delete_mask):
    """(M / contract_mask) \\ delete_mask, ground set relabelled in increasing order."""
    full = (1 << n) - 1
    rest = full & ~contract_mask & ~delete_mask
    rC = rk[contract_mask]
    return V.restrict(n, [rk[S | contract_mask] - rC for S in range(1 << n)], rest)


# ------------------------------------------------------------- (a) clone recursion
def swap_perm(n, p, q):
    def f(S):
        bp, bq = (S >> p) & 1, (S >> q) & 1
        S &= ~((1 << p) | (1 << q))
        return S | (bp << q) | (bq << p)
    return f


def clone_classes(n, rk):
    parent = list(range(n))

    def find(a):
        while parent[a] != a:
            a = parent[a]
        return a
    for p in range(n):
        for q in range(p + 1, n):
            f = swap_perm(n, p, q)
            if all(rk[S] == rk[f(S)] for S in range(1 << n)):
                parent[find(q)] = find(p)
    cls = {}
    for e in range(n):
        cls.setdefault(find(e), []).append(e)
    return list(cls.values())


def check_clone(n, rk, tag):
    full = (1 << n) - 1
    r = rk[full]
    gM = g(n, rk)
    for cl in clone_classes(n, rk):
        for m in range(2, len(cl) + 1):
            for T in itertools.combinations(cl, m):
                Tm = sum(1 << x for x in T)
                O = full & ~Tm
                a = rk[Tm]
                d = r - rk[O]
                if d == a:
                    J = sum(1 << x for x in T[:a])
                    rhs = pmul(g(*keep(n, rk, J, Tm & ~J)), g(*uniform(a, m)))
                    note('(a) clone blocks with d = a (direct sum)')
                else:
                    rhs = [0]
                    for j in range(d, a):
                        J = sum(1 << x for x in T[:j])
                        w = 1 << T[j]
                        Lj = keep(n, rk, J, Tm & ~J & ~w)
                        rhs = padd(rhs, pmul(g(*Lj), divt(g(*uniform(j + 1, m + 1)))))
                    for j in range(d + 1, a):
                        J = sum(1 << x for x in T[:j])
                        Dj = keep(n, rk, J, Tm & ~J)
                        rhs = padd(rhs, pmul(g(*Dj), g(*uniform(j, m))))
                    note('(a) clone blocks with d < a: identity (1)')
                if rhs != gM:
                    fail(('clone (1)', tag, T, gM, rhs))
        # specialization (2) for an independent pair with spanning complement
        for p, q in itertools.combinations(cl, 2):
            pq = (1 << p) | (1 << q)
            if rk[pq] == 2 and rk[full & ~pq] == r:
                rhs = padd(g(*V.delete(n, rk, q)), g(*V.contract(n, rk, p)),
                           pmul([0, 1], g(*keep(n, rk, 1 << p, 1 << q))))
                if rhs != gM:
                    fail(('clone (2)', tag, p, q))
                note('(a) independent clone pairs with spanning complement: identity (2)')


# ------------------------------------------------------------- (b) terminal-corank block factors
def local_poly(n, rk, kind):
    r = rk[(1 << n) - 1]
    keys = [(n - 1 - b, b) for b in range(0, n)]
    tot = V.mixed(n, [(rk, 'x', 0), (rk, kind, 1)], keys)
    return trim([tot[(n - 1 - b, b)] for b in range(0, n)])


def check_terminal(n, rk, tag):
    r = rk[(1 << n) - 1]
    c = n - r
    lo, co = V.loops(n, rk), V.coloops(n, rk)
    if n >= 2:
        P = local_poly(n, rk, 'yall')
        if not lo and not co:
            exp = pmul([0] * (c - 1) + [V.beta(n, rk)], [1, 1])
        else:
            exp = [0]
        if P != exp:
            fail(('nonterminal factor', tag, P, exp))
        note('(b) nonterminal block factors')
    if n >= 1 and not co:
        P = local_poly(n, rk, 'yp') if n >= 2 else [1]
        exp = [0] * (c - 1) + [(-1) ** (c - 1)]
        if P != exp:
            fail(('terminal factor', tag, P, exp))
        note('(b) terminal block factors')


# ------------------------------------------------------------- (c) ordinary-flat convolution
def check_flat(n, rk, tag):
    if n < 2 or not V.connected(n, rk):
        return
    full = (1 << n) - 1
    r = rk[full]
    gM = g(n, rk)
    fl = V.flats(n, rk)
    terms = {}
    for A in fl:
        if A == 0:
            continue
        Q = V.contract_set(n, rk, A)
        bQ = 0 if Q[0] == 0 else V.ncomp(*Q)
        gQ = [1] if Q[0] == 0 else g(*Q)
        plus = V.free_ext(*V.restrict(n, rk, A))
        terms[A] = pscale((-1) ** (r - rk[A] + bQ), pmul(shift_neg(gQ), g(*plus)))
    avg = [0]
    for p in range(n):
        rhs = padd([0], *[terms[A] for A in terms if (A >> p) & 1])
        if rhs != gM:
            fail(('ordinary-flat', tag, p, gM, rhs))
        note('(c) all-flat convolution (connected M, mark p)')
    weighted = padd([0], *[pscale(V.pc(A), terms[A]) for A in terms])
    if weighted != pscale(n, gM):
        fail(('weighted form', tag))
    note('(c) point-weighted form')


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    t0 = time.time()
    levels = V.all_matroids(nmax)
    counts = [len(levels[k]) for k in range(nmax + 1)]
    print('matroid counts n=0..%d: %s' % (nmax, counts), flush=True)
    for n in range(nmax + 1):
        for idx, rk in enumerate(levels[n]):
            tag = (n, idx)
            check_clone(n, rk, tag)
            check_terminal(n, rk, tag)
            check_flat(n, rk, tag)
        print('n=%d done (%.0fs)' % (n, time.time() - t0), flush=True)
    for k in sorted(STATS):
        print('  %-62s %d' % (k, STATS[k]))
    print('failures:', len(FAILS))
    if FAILS:
        sys.exit(1)
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
