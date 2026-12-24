#!/usr/bin/env python3
"""Finite sanity audit, not a component of the asymptotic proof. Python >=3.9."""
from collections import Counter
from functools import lru_cache as memo
from math import comb, prod


@memo(None)
def ordered(n, first=0):
    if n == 1:
        return (first,)
    return tuple((l, r) for k in range(1, n)
                 for l in ordered(k, first) for r in ordered(n-k, first+k))


@memo(None)
def labeled(mask):
    assert mask
    if mask & (mask - 1) == 0:
        return (mask.bit_length()-1,)
    low = mask & -mask
    def splits():
        a = (mask-1) & mask
        while a:
            if a & low:
                yield a
            a = (a-1) & mask
    return tuple((l, r) for a in splits()
                 for l in labeled(a) for r in labeled(mask ^ a))


def canon(t):
    if type(t) is int:
        return t, t
    (a, l), (b, r) = sorted(map(canon, t))
    return a, (l, r)


@memo(None)
def leaves(t):
    return 1 << t if type(t) is int else leaves(t[0]) | leaves(t[1])


@memo(None)
def spine(t, mark):
    if type(t) is int:
        assert t == mark
        return ()
    k = int(bool(leaves(t[1]) & (1 << mark)))
    return (leaves(t[1-k]).bit_count(),) + spine(t[k], mark)


def paths(t, p=()):
    if type(t) is not int:
        for k in (0, 1):
            yield p+(k,)
            yield from paths(t[k], p+(k,))


def at(t, p):
    for k in p:
        t = t[k]
    return t


def put(t, p, a):
    if not p:
        return a
    b = list(t)
    b[p[0]] = put(t[p[0]], p[1:], a)
    return tuple(b)


def flips(t):
    for p in paths(t):
        if type(at(t, p)) is int:
            continue
        r = p[:-1]
        l, h = at(t, r)
        a = (l[0], (l[1], h)) if not p[-1] else ((l, h[0]), h[1])
        yield put(t, r, a)


def rotations(t):
    # Directly implement the cut, suppression, adjacent-edge rule.
    for p in paths(t):
        r = p[:-1]
        a = at(t, p)
        u = put(t, r, at(t, r+(1-p[-1],)))
        choices = []
        if r:
            choices += [r[:-1], r[:-1]+(1-r[-1],)]
        if type(at(u, r)) is not int:
            choices += [r+(k,) for k in (0, 1)]
        for s in choices:
            yield canon(put(u, s, (a, at(u, s))))[1]
        for _ in range(4-len(choices)):
            yield t


def count_changes(t, walk, marks, multiplicity):
    ops = 0
    for m in marks:
        s = spine(t, m)
        merge = Counter(s[:k]+(s[k]+s[k+1],)+s[k+2:] for k in range(len(s)-1))
        changes = Counter()
        for u, f in walk.items():
            z = spine(u, m)
            ops += f
            if len(z) == len(s):
                assert sorted(z) == sorted(s)
            elif len(z) < len(s):
                changes[z] += f
            else:
                assert len(z) == len(s)+1  # reverse checked on the target
        for z, f in changes.items():
            assert 0 < f <= multiplicity * merge[z]
    return ops


def cat(k):
    return comb(2*k, k)//(k+1)


def h(a, b):
    # Unscaled coefficient: 4^(a+b) times [x^a y^b] U^2.
    numerator = 2*(2*a+1)*(2*b+1)*comb(2*a, a)*comb(2*b, b)
    q, rem = divmod(numerator, (a+b+1)*(a+b+2))
    assert not rem
    convolution = sum(cat(i+j)*cat(a+b-i-j)
                      for i in range(a+1) for j in range(b+1))
    assert convolution == q
    return q


def check_moments(N, forest):
    # Square roots are kept as formal symbols, indexed by radicand.
    counts, pair, energy = [Counter() for _ in range(N+1)], Counter(), 0
    masses = Counter()
    for t in forest:
        for a in range(N+1):
            s = spine(t, a)
            assert sum(s) == N
            masses[s] += 1
            counts[a].update(s)
            pair.update(x*y for i, x in enumerate(s)
                        for j, y in enumerate(s) if i != j)
            energy += sum(map(min, s, s[1:]))
    for a in range(N+1):
        b = N-a
        for j in range(1, N+1):
            left = h(a-j,b) if j <= a else 0
            right = h(a,b-j) if j <= b else 0
            assert counts[a][j] == cat(j-1)*(left+right)
    predicted, predicted_energy = Counter(), 0
    for j in range(1, N):
        for k in range(1, N+1-j):
            r = N-j-k
            coeff = cat(j-1)*cat(k-1)
            predicted[j*k] += 8*coeff*(2*r+1)*comb(2*r, r)
            predicted_energy += 4*coeff*4**r*min(j,k)
    assert pair == predicted
    assert energy == predicted_energy
    return masses


def check(N):
    forest = ordered(N+1)
    assert len(set(forest)) == len(forest) == cat(N)
    masses = check_moments(N, forest)
    plane_steps = 0
    adj = {t: Counter(flips(t)) for t in forest}
    for t, walk in adj.items():
        assert sum(walk.values()) == N-1
        assert all(adj[u][t] == f == 1 for u, f in walk.items())
        plane_steps += count_changes(t, walk, range(N+1), 1)
    print(f'N={N}: {len(forest)} plane trees; {plane_steps} marked flip checks')
    if N > 5:
        return
    clades = labeled((1 << (N+1))-1)
    assert len(set(clades)) == len(clades) == prod(range(1, 2*N, 2))
    actual = Counter(spine(t, 0) for t in clades)
    assert set(actual) == set(masses)
    for s, f in masses.items():
        assert actual[s]*(N+1)*len(forest) == f*len(clades)
    directed = 0
    adj = {t: Counter(rotations(t)) for t in clades}
    for t, walk in adj.items():
        assert sum(walk.values()) == 8*N
        assert all(adj[u][t] == f for u, f in walk.items())
        directed += count_changes(t, walk, [0], 8)
    print(f'N={N}: {len(clades)} cladograms; {directed} rotation choices')


if __name__ == '__main__':
    for N in range(2, 9):
        check(N)

