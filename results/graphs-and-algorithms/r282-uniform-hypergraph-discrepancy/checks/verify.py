"""Exact replay for the exact-denominator and discrepancy construction (Python 3.10+).

Each large test starts from a literal binary Walsh/Paley system as in the
companion manuscript, with either sign of z. The final matrix is tested by
fraction-free elimination of its transpose. This supplies a certificate
against *every* possible filler coloring, not a random sample of colorings.
Small tests also exercise both constructions when m actually equals snd(n/2).
"""
from math import lcm


def solve_first(mat):
    """Return det(M) and det(M) M^{-1}e_1 with no rational operations."""
    n = len(mat)
    a = [list(r) + [int(i == 0)] for i, r in enumerate(mat)]
    prev = sign = 1
    for i in range(n-1):
        p = next(j for j in range(i, n) if a[j][i])
        if i != p:
            a[i], a[p] = a[p], a[i]
            sign *= -1
        row = a[i]
        pivot = row[i]
        for j in range(i+1, n):
            b = a[j]
            f = b[i]
            if not f and pivot == prev:
                continue
            for k in range(i+1, n+1):
                u = pivot*b[k] - f*row[k]
                assert u % prev == 0
                b[k] = u//prev
            b[i] = 0
        prev = pivot
    det = sign*a[-1][-2]
    x = [0]*n
    for i in reversed(range(n)):
        rhs = det*a[i][n]-sum(a[i][j]*x[j] for j in range(i+1, n))
        assert rhs % a[i][i] == 0
        x[i] = rhs//a[i][i]
    assert [dot(r, x) for r in mat] == [det] + [0]*(n-1)
    return det, x


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def literal(rows):
    n = len(rows)
    assert all(0 <= j < n for r in rows for j in r)
    return [[int(j in r) for j in range(n)] for r in rows]


def append(rows, indices):
    ids = list(indices)
    col = len(rows)
    assert len(ids) == len(set(ids)) and all(0 <= j < col for j in ids)
    rows.append(set(ids) | {col})
    return col


def walsh_input(first):
    """S=16, T=4, p=3, field polynomial X^4+X+1."""
    def Q(i, j):
        return (-1)**((i & j).bit_count())

    def pi(i):
        return (i << 1) ^ (19 if i & 8 else 0)

    def eps(i):
        return Q(i % 4, i // 4)

    seq = [first]
    for _ in range(14):
        seq.append(pi(seq[-1]))
    assert set(seq) == set(range(1, 16)) and pi(seq[-1]) == first
    C = [[0, -1, 1, -1], [1, 0, -1, -1], [-1, 1, 0, -1], [1, 1, 1, 0]]
    H = [[sum(Q(i, pi(u))*eps(u)*Q(u, j) for u in range(16))//4
          for j in range(16)] for i in range(16)]
    assert set(sum(H, [])) == {-1, 1}
    rows = [{0}] + [set() for _ in range(64)]

    def x(j, v):
        return 1 + 16*j + v

    def neg(i):
        return append(rows, [i])

    def plus(ids):
        return neg(append(rows, ids))

    powers = [0]
    for j in range(4):
        t = plus([x(j, v) for v in range(16) if Q(seq[-3], v) == 1])
        triple = plus([t, neg(neg(t)), neg(neg(t))])
        powers.append(triple if eps(seq[-2])*eps(seq[-3]) == -1 else neg(triple))
    copies = []
    for u in powers:
        a, b = neg(u), neg(u)
        copies.append({-1: [a, b], 1: [neg(a), neg(b)]})
    for j in range(4):
        rows[x(j, 0)] = {x(j, v) for v in range(16)}
        for v in range(1, 16):
            row = {x(j, v)} | {x(k, r) for k in range(4) for r in range(16)
                                if C[j][k]*H[v][r] == -1}
            feedback = [int(j == 0)] + [int(j == k+1)-eps(seq[-1])*C[j][k] for k in range(4)]
            for k, g in enumerate(feedback):
                c = -Q(first, v)*g
                if c:
                    row.update(copies[k][1 if c > 0 else -1][:abs(c)])
            rows[x(j, v)] = row
    return rows, powers


def mersenne(d):
    # Greedy works since 2^(i+1)-1=2(2^i-1)+1.
    out = []
    for i in reversed(range(1, d.bit_length()+1)):
        k, d = divmod(d, 2**i-1)
        assert k in (0, 1, 2)
        out.append(k)
    assert d == 0
    return out[::-1]


def realize(m, first=None):
    rows, powers = walsh_input(first) if first else ([{0}], [0])
    a, b = append(rows, [0]), append(rows, [0])
    banks = []
    for u in powers:
        r = append(rows, [u])
        banks.append({1: [u, append(rows, [r])], -1: [r, append(rows, [u])]})
    det, c = solve_first(literal(rows))
    assert det == 1 and all(c) and c[0] == 1 and c[a] == c[b] == -1
    z = c[powers[1]] if first else 2
    assert [c[j] for j in powers] == [z**j for j in range(len(powers))]
    if first:
        assert abs(z) == 71663616
    bank = [g[1 if c[j] > 0 else -1] for g, j in zip(banks, powers)]
    assert all([c[u] for u in g] == [abs(z)**j]*2 for j, g in enumerate(bank))
    rem = m + sum(v for v in c if v < 0)
    assert rem > 0
    ds = []
    for j in range(len(powers)-1):
        rem, digit = divmod(rem, abs(z))
        ds.append(mersenne(digit))
    ds.append(mersenne(rem))
    accum = []
    for i in reversed(range(max(map(len, ds)))):
        ids = accum + [u for j, d in enumerate(ds) if i < len(d) for u in bank[j][:d[i]]]
        if ids:
            r = append(rows, ids)
            c.append(-sum(c[u] for u in ids))
            accum = [append(rows, [r]), append(rows, [r])]
            c.extend([-c[r], -c[r]])
    assert all(c) and -sum(v for v in c if v < 0) == m
    rows[0] = set()
    negative = {i for i, v in enumerate(c) if v < 0}
    A = literal([r ^ negative for r in rows])
    assert len(set(map(tuple, A))) == len(A)
    v = list(map(abs, c))
    assert all(dot(row, v) == m for row in A) and v[0] == 1
    d, lam = solve_first(list(zip(*A)))
    assert abs(d) == m
    if d < 0:
        lam = [-v for v in lam]
    assert sum(lam) == 1
    if first:
        print(f"z={z}, order={len(A)}, determinant={d}, exact denominator={m}")
    return A, v, lam, a, b


def check_remainder(system, m, n):
    A, v, lam, a, b = system
    q, rem = divmod(n, m)
    assert n % 2 == 0 and n//2 % m != 0
    if q % 2:
        size = rem
        counts = [q*x for x in v]
        y = [1]*len(A)
    else:
        size = m-rem
        counts = [(q+1)*x for x in v]
        counts[a] -= size
        counts[b] -= size
        y = [row[a]+row[b]-1 for row in A]
    assert all(val in (0, 1) for val in y)
    assert min(counts) > 0 and 0 <= size < m
    assert all(dot(row, counts) + j*size == n for row, j in zip(A, y))
    # lam^T A = m e_1^T. A balanced coloring would force n/2-j*(lam^T y)
    # divisible by m for some integer 0<=j<=size. Check the entire interval.
    weight = dot(lam, y)
    assert weight == (1 if q % 2 else -1)
    lo, hi = sorted((n//2, n//2 - size*weight))
    assert hi//m == (lo-1)//m
    if m < 100:
        assert all((n//2-j*weight) % m for j in range(size+1))


if __name__ == "__main__":
    for seed, m in [(1, 10**43+13), (5, 3**90)]:
        system = realize(m, seed)
        for q in (2*m, 2*m+1):
            for r in (1, m//2, m-2):
                size = q*m + r
                size += size % 2
                check_remainder(system, m, size)
    total = [0, 0]
    base = 1
    for m in range(2, 54):
        if m >= 5 and base % m:
            system = realize(m)
            for i in range(1, 2*m+1):
                n = 2*base*i
                if n//2 % m and n > m*m:
                    check_remainder(system, m, n)
                    total[(n//m) % 2] += 1
        base = lcm(m, base)
    print(f"small snd tests: {total[0]} even quotients, {total[1]} odd quotients")
