"""Exact checks for Fixed-Slack-Hypergraph-Colorings.md.

Python 3.10+, no third-party packages. Tests are diagnostics, not used as
premises in the asymptotic proof. In particular tiny copy counts used to
exhaust the calibration test need not meet the theorem's size inequalities.
"""
from collections import Counter
from itertools import product


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def Q(i, j):
    return (-1)**((i & j).bit_count())


def snd(x):
    y = 2
    while x % y == 0:
        y += 1
    return y


def arithmetic():
    count = 0
    for p in range(2, 10):
        for r in range(21):
            b = 4*(r+2)
            v = 99
            for d in range(b):
                k = v*b+d
                n = p*k+r
                e = 0 if not d else (p-1 if (p-1)*(b-d) > r else p)
                n0 = p*v+e
                delta = n-b*n0
                t = (k-max(0, delta)+b-1)//b
                assert p*t >= n0
                assert p*t > n0 or k <= b*t <= k+r//(p-1)
                count += 1
    print("bounded-size arithmetic:", count)
    count = [0, 0]
    for u in range(1, 20000):
        s0 = snd(u)
        e = min(u%s0, (-u)%s0)
        a = snd(e)
        if a >= s0:
            continue
        M = a*s0
        assert u % a == 0 and 2*min(u%M, (-u)%M) >= s0
        for p in range(2, 9):
            n0 = p*u
            q = n0//M
            qp = min((z for z in [q, q+1] if z % p), key=lambda x: abs(n0-x*M))
            assert 2*abs(n0-qp*M) <= 2*M-s0
            count[qp-q] += 1
    print("margin tests, lower/upper multiple:", *count)


def pairings(B):
    m = B-1
    out = [[(m, j)] + [((j-i)%m, (j+i)%m) for i in range(1, B//2)]
           for j in range(m)]
    assert all(len(set(sum(t, ()))) == B for t in out)
    assert len({tuple(sorted(x)) for t in out for x in t}) == B*(B-1)//2
    return out


def exhaust_calibration(p, B, groups):
    # All colorings of one vertex per group-copy. Retain even colorings
    # satisfying only the NECESSARY inequalities between paired tests.
    ms = pairings(B)
    size = 1 << (B//2*groups - 1).bit_length()
    configs = list(product(range(p), repeat=B))
    tables = []
    for g in range(groups):
        one = []
        for config in configs:
            vec = []
            for match in ms:
                for h in range(size):
                    counts = [0]*p
                    for j, (u, v) in enumerate(match):
                        sign = Q(h, g*(B//2)+j)
                        counts[config[u]] += sign
                        counts[config[v]] -= sign
                    vec.extend(counts)
            mode = Counter(config).most_common(1)[0][0]
            bad = {i for i in range(B) if config[i] != mode}
            neq = sum(config[i] != config[j] for i in range(B) for j in range(i))
            one.append((vec, bad, neq))
        tables.append(one)
    totals = [0, 0, 0]
    maxbad = [0, 0, 0]
    for entries in product(*tables):
        if groups == 2:
            vv = [x+y for x, y in zip(entries[0][0], entries[1][0])]
        else:
            vv = entries[0][0]
        # Independent check of the orthogonality identity.
        mismatches = sum(neq for _, _, neq in entries)
        norm = sum(x*x for x in vv)
        assert norm == 2*size*mismatches
        mx = max(map(abs, vv))
        badslots = sum(len(bad) for _, bad, _ in entries)
        assert B*badslots <= 2*(norm//(2*size))
        for r in (1, 2):
            if mx <= r:
                assert badslots <= 2*p*r*r
                clean = set(range(B)).difference(*(bad for _, bad, _ in entries))
                assert len(clean) >= B - 2*p*r*r
                totals[r] += 1
                maxbad[r] = max(maxbad[r], badslots)
    print(f"p={p}, B={B}, groups={groups}: all {p**(B*groups)} colorings, "
          f"survive r=1,2: {totals[1:]}, max nonmodal: {maxbad[1:]}")


def walsh_test(first, impulse, p):
    S, T, D, L = 16, 4, 2, 15
    C = [[0, -1, 1, -1], [1, 0, -1, -1], [-1, 1, 0, -1], [1, 1, 1, 0]]

    def pi(x):
        return (x << 1) ^ (19 if x >= 8 else 0)

    def eps(x):
        return Q(x % 4, x//4)

    seq = [first]
    while len(seq) < L:
        seq.append(pi(seq[-1]))
    assert set(seq) == set(range(1, S))
    H = [[sum(Q(i, pi(u))*eps(u)*Q(u, j) for u in range(S))//4
          for j in range(S)] for i in range(S)]
    assert set(sum(H, [])) == {-1, 1}
    z = D*(-12)**7
    for t in seq[:-1]:
        z *= eps(t)
    assert abs(z) == 71663616

    # Perturb just one unprotected Walsh equation. Scaling by p*S makes
    # every perturbation integral and preserves the required congruences.
    E = [[0]*T for _ in range(L+1)]
    E[impulse[0]][impulse[1]] = p*S

    def run(start, error):
        modes = [None, list(start)]
        for t in range(2, L+1):
            modes.append([D*eps(seq[t-2])*dot(C[j], modes[-1]) + error*E[t][j]
                          for j in range(T)])
        return modes

    forced = run([0]*T, 1)[L]
    assert all(x % (2*4) == 0 for x in forced)
    perturb = [0]
    for x in forced:
        perturb.append(z*perturb[-1]+x//8)
    unit = [z**j for j in range(T+1)]
    modes = [run([S*x for x in unit[:-1]], 0), run([S*x for x in perturb[:-1]], 1)]
    for j in range(T+1):
        gap = abs(perturb[j]*z**T - perturb[T]*z**j)
        assert gap*D**8 <= 4*p*abs(z)**T
    # Each coordinate stores its unit and perturbed-homogeneous values.
    values = [(1, 0)]
    rows = [set()]
    expected = [0]
    parts = {}

    def index(j, v):
        return 1 + j*S + v

    def negsum(ids):
        ids = list(ids)
        loc = len(values)
        assert len(set(ids)) == len(ids) and all(0 <= i < loc for i in ids)
        values.append(tuple(-sum(values[i][l] for i in ids) for l in range(2)))
        assert values[-1][0] != 0
        rows.append(set(ids) | {loc})
        expected.append(0)
        return loc

    def neg(i):
        return negsum([i])

    def signs(i):
        return {1: i, -1: neg(i)}

    def add(ids):
        return neg(negsum(ids))

    def times(i, t):
        a = i
        for bit in bin(abs(t))[3:]:
            a = add([a, neg(neg(a))])
            if bit == "1":
                a = add([a, i])
        return a if t > 0 else neg(a)

    def checkrow(ids, error=0):
        v = list(ids)
        assert len(set(v)) == len(v)
        rows.append(set(v))
        expected.append(error)

    protected = [1, 2, 3, 4, 5, 6, 7, 8, L-2, L-1, L]
    for j in range(T):
        for v in range(S):
            y = [sum(Q(seq[t-1], v)*m[t][j] for t in range(1, L+1)) for m in modes]
            assert all(x % S == 0 for x in y)
            values.append(tuple(x//S for x in y))
            assert values[-1][0] != 0
            mask = (j, values[-1][0] > 0, tuple(Q(seq[t-1], v) for t in protected))
            parts.setdefault(mask, []).append(index(j, v))

    for j in range(T):
        checkrow(index(j, v) for v in range(S))
    powers = [0]
    for j in range(T):
        half = add(index(j, v) for v in range(S) if Q(seq[-3], v) == 1)
        powers.append(times(half, -3*eps(seq[-2])*eps(seq[-3])))
    assert [values[u] for u in powers] == list(zip(unit, perturb))
    copies = [(signs(i), signs(neg(neg(i)))) for i in powers]
    # Build the actual protected equations via signed group sums.
    group = {mask: signs(add(ids)) for mask, ids in parts.items()}
    y, dy = {}, {}
    for t in protected:
        for j in range(T):
            tmp = negsum(g[-m[2][protected.index(t)]] for m, g in group.items() if m[0] == j)
            assert values[tmp] == tuple(z0[t][j] for z0 in modes)
            y[t, j] = signs(tmp)
            dy[t, j] = signs(times(tmp, D))
    for j in range(T):
        checkrow([y[1, j][1], times(powers[j], -S)])
        checkrow([y[L, j][1], times(powers[j+1], -8)])
    for t in [2, 3, 4, 5, 6, 7, 8, L-1, L]:
        for j in range(T):
            checkrow([y[t, j][1]] + [dy[t-1, i][-C[j][i]*eps(seq[t-2])]
                                     for i in range(T) if C[j][i]])

    start_ordinary = len(rows)
    for j in range(T):
        for v in range(S):
            row = [index(j, v)] + [index(i, r) for i in range(T) for r in range(S)
                                     if C[j][i]*H[v][r] == -1]
            feed = [int(j == 0)] + [int(j == i+1)-eps(seq[-1])*C[j][i] for i in range(T)]
            for ii, f in enumerate(feed):
                a = -Q(first, v)*f
                if a:
                    row.extend(g[1 if a > 0 else -1] for g in copies[ii][:abs(a)])
            res = p*Q(seq[impulse[0]-1], v) if j == impulse[1] else 0
            checkrow(row, res)
    # Private variables and a sample of nontrivial Mersenne digits.
    al_row = len(rows)
    al, be = neg(0), neg(0)
    acc = []
    for step in (2, 0, 1, 2, 1):
        bank = [g[1 if z > 0 or i % 2 == 0 else -1] for i, gs in enumerate(copies)
                for g in gs[:step]]
        vv = negsum(acc+bank)
        acc = [neg(vv), neg(vv)]
    assert all(sum(values[i][0] for i in a) == 0 for a in rows)
    assert [sum(values[i][1] for i in a) for a in rows] == expected
    negset = {i for i, v in enumerate(values) if v[0] < 0}
    M = -sum(values[i][0] for i in negset)
    literal = [a ^ negset for a in rows]
    assert all(sum(abs(values[i][0]) for i in a) == M for a in literal)
    for nr, a in enumerate(literal):
        if not start_ordinary <= nr < al_row:
            for ids in parts.values():
                assert len(a.intersection(ids)) in (0, len(ids))

    # Set p simultaneous centered vectors summing to zero, with nonzero
    # signed errors in two colors. All congruences must hold. The filler
    # nonnegativity obstruction must occur, in each of the two orientations.
    for lam in (0, 1):
        pm = 1-2*lam
        q = p*M*M-1
        length = M//2
        length += (pm*M-length) % p
        assert (q*M+pm*length) % p == 0
        nums = [q*abs(v[0])-lam*length*int(i in (al, be)) for i, v in enumerate(values)]
        A_fill = [1-lam*int(j in (al_row, al_row+1)) for j in range(len(rows))]
        assert all(sum(nums[i] for i in row)+length*y0 == q*M+pm*length
                   for row, y0 in zip(literal, A_fill))
        vectors = []
        forced_counts = []
        for color in range(p):
            w = 1 if color < p-1 else 1-p
            err = int(color == 0)-int(color == 1)
            X = [w*a+err*b for a, b in values]
            f = pm*sum(X[i] for i in negset)
            X[al] += lam*f
            X[be] += lam*f
            d = [-x if i in negset else x for i, x in enumerate(X)]
            assert (f+length) % p == 0
            assert all((u+t) % p == 0 and u+t >= 0 for u, t in zip(d, nums))
            assert all(sum(d[i] for i in row)+f*flag == err*res
                       for row, flag, res in zip(literal, A_fill, expected))
            vectors.append(d)
            forced_counts.append((f+length)//p)
        assert all(sum(vec) == 0 for vec in zip(*vectors))
        assert sum(forced_counts) == length
        assert min(forced_counts) < 0
    return z, len(values), len(literal)


if __name__ == "__main__":
    arithmetic()
    exhaust_calibration(3, 6, 2)
    exhaust_calibration(4, 8, 1)
    count = 0
    for first in (1, 5):
        for p in (3, 4, 7):
            for impulse in product(range(9, 14), range(4)):
                z, t, edges = walsh_test(first, impulse, p)
                count += 2
            print(f"p={p}, z={z}, types before filler={t}, rows={edges}, 40 tests")
    print("protected systems, both filler signs:", count)
