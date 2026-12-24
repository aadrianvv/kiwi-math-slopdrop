"""Exact finite certificate for LAUDONE.md. Python 3.10+, standard library."""
from collections import Counter
from fractions import Fraction as Q


M = 27
LIMIT = 150
BETA = Q(87, 50)


def turn(state, d):
    """Add a cut d positions later in the other row, closing a rainbow."""
    w = len(state)
    span = w + d
    if sum(i == j for i, j in enumerate(state)) + span % 2 > 2:
        return None
    used = set()
    result = []
    # Trace the component from each new socket until a socket or an endpoint.
    for start in range(w, span):
        i = start
        while True:
            k = span - 1 - i
            if k == i:
                result.append(start - w)
                break
            if k >= w:
                result.append(k - w)
                break
            i = state[k]
            used.update((k, i))
            if i == k:
                result.append(start - w)
                break
    if len(used) != w:
        return None
    return tuple(result)


def close(state, t):
    """Finish with a rainbow of span w+t and a rainbow of span t."""
    last = turn(state, t)
    if last is None:
        return False
    # The product of the state involution and the last reversal must be cyclic.
    i = 0
    for j in range(1, t + 1):
        i = t - 1 - last[i]
        if i == 0:
            return j == t
    raise AssertionError("not a permutation")


def tables():
    layers = [Counter() for _ in range(M+1)]
    layers[1][(0,)] = 1
    u, v, p, g, h = ([0]*(M+1) for _ in range(5))
    for i in range(1, M+1):
        for state, mult in layers[i].items():
            ends = sum(r == s for r, s in enumerate(state))
            assert ends in (1, 2)
            (u if ends == 1 else v)[i] += mult
            for t in range(1, 2*(M+1-i)+1):
                if not close(state, t):
                    continue
                if t == 1:
                    p[i] += mult
                if i+t-1 <= M:
                    g[i+t-1] += mult
                if t % 2:
                    h[i+t//2] += mult
                else:
                    g[i+t//2-1] += mult
            for d in range(1, M+1-i):
                if ends + d % 2 <= 2:
                    same = state + tuple(reversed(range(len(state), len(state)+d)))
                    layers[i+d][same] += mult
                if d >= 2:
                    opposite = turn(state, d)
                    if opposite is not None:
                        layers[i+d][opposite] += mult
        layers[i].clear()
    for name, row in zip("uvpgh", (u, v, p, g, h)):
        print(name, *row[1:])
    return u, v, p, g, h


def checks():
    u, v, p, g, h = tables()
    assert sum(p[i] / BETA**i for i in range(1, M+1)) > 1
    for n in range(M+1, LIMIT+1):
        u.append(sum(u[:n-1]))
        v.append(sum(u[:n]) + 2*sum(v[n-2::-2]))

    e = []
    for n in range(LIMIT+1):
        base = 1 if n == 0 else (-1 if n in (1, 2) else 0)
        e.append(base + sum(p[j]*e[n-j] for j in range(1, min(n, M)+1)))
    assert [(i, c) for i, c in enumerate(e) if c < 0] == [(2, -1), (3, -1)]

    for f, target in ((g, Q(3, 5)), (h, Q(1, 10))):
        def error(j):
            if j <= M:
                return 0
            if f is h:
                return sum(u[:j+1])
            return 2*(sum(u[:j+1]) + sum(v[:j+1]))
        for n in range(LIMIT+1):
            main = sum(f[j]*e[n-j] for j in range(1, min(n, M)+1))
            strict = n >= 2 and (f is g or n >= 4)
            assert main >= error(n-2) + error(n-3) + int(n == 2) + int(strict), n
            if n > LIMIT-M:
                assert main >= target * BETA**n, n

    for n in range(LIMIT-3, LIMIT+1):
        assert u[n] <= BETA**n / 1000
        assert v[n] <= BETA**n / 5
        assert sum(u[:n+1]) <= BETA**n / 100
        assert sum(u[:n+1])+sum(v[:n+1]) <= BETA**n / 2
    assert 1/BETA + 1/BETA**2 < 1
    assert 3/(5*BETA**2) + Q(1, 1000) < Q(1, 5)
    assert 1/(100*BETA) + Q(1, 1000) < Q(1, 100)
    assert 1/(2*BETA) + Q(201, 1000) < Q(1, 2)
    assert 1/BETA**2 + 1/BETA**3 < Q(3, 5)
    print("All certificate inequalities hold.")


if __name__ == "__main__":
    checks()
