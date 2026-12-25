"""Exact small-instance checks for PROOF.md (pemantle-tree-capacity).  Not part of the proof.
Usage: python check.py     (standard library only, exact rationals, under a minute)
1. first-witness law nu by full enumeration: checks J(nu) <= 2 P and records E_p(nu)/J(nu);
2. random measures nu: records max E_p/J (Theorem B says it is bounded by an absolute constant)."""
import random, itertools
from fractions import Fraction as Fr
rnd = random.Random(7)

def tree(N, maxkids, cap):
    par, lev = [None], [0]; cur = [0]
    for k in range(N):
        nxt = []
        for v in cur:
            for _ in range(rnd.randint(1, maxkids)):
                if len(par) <= cap - (N - k):
                    par.append(v); lev.append(k + 1); nxt.append(len(par) - 1)
        if not nxt: par.append(cur[0]); lev.append(k + 1); nxt = [len(par) - 1]
        cur = nxt
    anc = {}
    for w in cur:
        p = [w]
        while p[-1]: p.append(par[p[-1]])
        anc[w] = tuple(reversed(p))              # root, v1, ..., w
    leaves = sorted(anc, key=lambda w: anc[w])     # depth-first order
    return anc, leaves

def quantities(nu, anc, leaves, B, mu, N):
    """nu: dict (w, y) -> mass.  Returns total, J, E_p from the pair definitions."""
    pr = lambda y: __import__('math').prod((mu[s] for s in y), start=Fr(1))
    p = [sum(pr(y) for y in {z[:k] for z in B}) for k in range(N + 1)]
    marg, mass = {}, {}
    for (w, y), m in nu.items():
        mass[w] = mass.get(w, 0) + m
        for k in range(N + 1): marg[w, y[:k]] = marg.get((w, y[:k]), 0) + m
    J = E = Fr(0)
    for w in mass:
        for x in mass:
            k = sum(a == b for a, b in zip(anc[w], anc[x])) - 1
            E += mass[w] * mass[x] / p[k]
            J += sum(marg[w, y] * marg.get((x, y), 0) / pr(y) for y in {z[:k] for z in B} if (w, y) in marg)
    return sum(mass.values()), J, E

worst = Fr(0); cnt = 0
while cnt < 150:
    N = rnd.choice([2, 3]); anc, leaves = tree(N, 3, 8)
    S = [0, 1, 2]; a = [rnd.randint(1, 5) for _ in S]; mu = [Fr(x, sum(a)) for x in a]
    B = [y for y in itertools.product(S, repeat=N) if rnd.random() < rnd.choice([.15, .4, .7])]
    if not B: continue
    Bs = set(B); verts = sorted({v for w in leaves for v in anc[w][1:]}); nu = {}; P = Fr(0)
    for lab in itertools.product(S, repeat=len(verts)):
        X = dict(zip(verts, lab))
        for w in leaves:
            y = tuple(X[v] for v in anc[w][1:])
            if y in Bs:
                m = Fr(1)
                for s in lab: m *= mu[s]
                nu[w, y] = nu.get((w, y), 0) + m; P += m; break
    tot, J, E = quantities(nu, anc, leaves, B, mu, N)
    assert tot == P and J <= 2 * P and J >= P * P
    worst = max(worst, E / J); cnt += 1
print("first-witness law: 150 random instances, J <= 2P always; max E_p/J = %.4f" % float(worst))
worst = Fr(0)
for _ in range(4000):
    N = rnd.choice([2, 3, 4]); anc, leaves = tree(N, 3, 14); S = [0, 1]
    q = Fr(rnd.randint(1, 9), 10); mu = [q, 1 - q]
    B = [y for y in itertools.product(S, repeat=N) if rnd.random() < .6]
    if not B: continue
    nu = {(w, y): Fr(rnd.randint(1, 20)) for w in leaves for y in B if rnd.random() < .3}
    if not nu: continue
    t, J, E = quantities(nu, anc, leaves, B, mu, N)
    worst = max(worst, E / J)
print("random measures: max E_p/J = %.4f" % float(worst))
