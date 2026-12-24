"""Exact finite replay for the anti-Hadamard and determinant construction.

Run from the proof directory: python3 -I -B checks/verify.py

Standard library only. Builds the literal binary matrices, not their Schur
complements. Checks the determinant with fraction-free elimination and the
first inverse column by integer back substitution. The last tests compute
the determinant afresh after replacing the first row for signed integers.
"""
from math import isqrt


class BinarySystem:
    """Each entry of rows is a set of column indices carrying a one."""

    def __init__(self, size):
        self.rows = [set() for _ in range(size)]
        self.rows[0] = {0}

    def negsum(self, cols):
        cols = list(cols)
        j = len(self.rows)
        assert len(set(cols)) == len(cols) and all(0 <= i < j for i in cols)
        self.rows.append(set(cols) | {j})
        return j

    def neg(self, col):
        return self.negsum([col])

    def add(self, cols):
        return self.neg(self.negsum(cols))

    def double(self, col):
        return self.add([col, self.neg(self.neg(col))])

    def times(self, col, k):
        assert k
        val = col
        for bit in bin(abs(k))[3:]:
            val = self.double(val)
            if bit == "1":
                val = self.add([col, val])
        return self.neg(val) if k < 0 else val

    def signs(self, col):
        n = self.neg(col)
        c = self.neg(n)
        return {1: [col, c], -1: [n, self.neg(c)]}

    def clone(self):
        ans = BinarySystem(1)
        ans.rows = [set(r) for r in self.rows]
        return ans

    def literal(self):
        n = len(self.rows)
        assert all(all(0 <= j < n for j in row) for row in self.rows)
        return [[int(j in row) for j in range(n)] for row in self.rows]


def exact_eliminate(matrix, solve=False):
    """Bareiss with row pivoting. If solve=True, also solve for e_0."""
    n = len(matrix)
    assert all(len(row) == n for row in matrix)
    width = n + int(solve)
    a = [row[:] + ([int(i == 0)] if solve else []) for i, row in enumerate(matrix)]
    prev = sign = 1
    for i in range(n - 1):
        ip = next((k for k in range(i, n) if a[k][i]), None)
        if ip is None:
            assert not solve
            return 0
        if ip != i:
            a[ip], a[i] = a[i], a[ip]
            sign *= -1
        row = a[i]
        pivot = row[i]
        for k in range(i + 1, n):
            other = a[k]
            f = other[i]
            if not f and pivot == prev:
                continue
            for j in range(i + 1, width):
                v = pivot * other[j] - f * row[j]
                assert v % prev == 0
                other[j] = v // prev
            other[i] = 0
        prev = pivot
    determinant = sign * a[-1][n-1]
    if not solve:
        return determinant
    assert determinant == 1
    sol = [0] * n
    for i in reversed(range(n)):
        rhs = a[i][n] - sum(a[i][j] * sol[j] for j in range(i + 1, n))
        assert rhs % a[i][i] == 0
        sol[i] = rhs // a[i][i]
    assert [sum(x*y for x, y in zip(row, sol)) for row in matrix] == [1] + [0]*(n - 1)
    return determinant, sol


def walsh(a, v):
    return 1 - 2 * ((a & v).bit_count() % 2)


def construct(s, p, initial=1):
    """Use primitive binary polynomials x^4+x+1 and x^6+x+1."""
    t = p + 1
    d = isqrt(s)
    assert d*d == s and d % 4 == 0
    assert all(p % j for j in range(2, isqrt(p) + 1))
    sigma = 1 if p % 4 == 1 else -1
    squares = {i*i % p for i in range(1, p)}
    C = [[0 if j == k else 1 if j == p else sigma if k == p
          else 1 if (j-k) % p in squares else -1 for k in range(t)] for j in range(t)]
    for i in range(t):
        for j in range(t):
            assert sum(C[i][k] * C[k][j] for k in range(t)) == (sigma*p if i == j else 0)

    def advance(a):
        return (a << 1) ^ ((s + 3) if a >= s//2 else 0)

    def phase(a):
        return walsh(a % d, a // d)

    cycle = [initial]
    for _ in range(s-2):
        cycle.append(advance(cycle[-1]))
    assert set(cycle) == set(range(1, s)) and advance(cycle[-1]) == initial
    H = []
    for v in range(s):
        row = []
        for w in range(s):
            value = sum(walsh(v, advance(a))*phase(a)*walsh(a, w) for a in range(s))
            assert abs(value) == d
            row.append(value // d)
        H.append(row)

    sys = BinarySystem(1 + s*t)
    def x(j, v):
        return 1 + j*s + v

    helpers = []
    coeff = d//4 * sigma * p * phase(cycle[-2]) * phase(cycle[-3])
    for j in range(t):
        pos = sys.add([x(j, v) for v in range(s) if walsh(cycle[-3], v) == 1])
        helpers.append(sys.times(pos, coeff))
    powers = [0] + helpers
    signed = [sys.signs(a) for a in powers]
    for j in range(t):
        sys.rows[x(j, 0)] = {x(j, v) for v in range(s)}
        for v in range(1, s):
            row = {x(j, v)}
            for k in range(t):
                if j != k:
                    row.update(x(k, w) for w in range(s) if C[j][k] * H[v][w] == -1)
            g = [int(j == 0)] + [int(k + 1 == j) - phase(cycle[-1])*C[j][k] for k in range(t)]
            for a, val in enumerate(g):
                coef = -walsh(initial, v)*val
                if coef:
                    assert abs(coef) <= 2
                    copies = signed[a][1 if coef > 0 else -1][:abs(coef)]
                    assert not row.intersection(copies)
                    row.update(copies)
            sys.rows[x(j, v)] = row

    # Compare against a separately computed symbolic prediction only after
    # constructing the binary matrix and solving by integer elimination.
    det, output = exact_eliminate(sys.literal(), solve=True)
    z = (d//2) * (sigma*p*(s//4))**((s-2)//2)
    for a in cycle[:-1]:
        z *= phase(a)
    assert [output[i] for i in powers] == [z**j for j in range(t+1)]
    print(f"s={s}, p={p}, start={initial}, order={len(sys.rows)}, det={det}, "
          f"radix sign={1 if z>0 else -1}, final bits={abs(output[powers[-1]]).bit_length()}")
    return sys, powers, signed, z


def encode(sys, signed, z, h):
    """Replace the input row by a signed base-z readout, using only bits."""
    ss = sys.clone()
    t = len(signed) - 1
    assert abs(h) < abs(z)**t
    ds = []
    a = abs(h)
    for j in range(t):
        a, rem = divmod(a, abs(z))
        ds.append(rem * (-1 if h < 0 else 1) * (-1 if z < 0 and j % 2 else 1))
    assert a == 0 and sum(d*z**j for j, d in enumerate(ds)) == h
    acc = ss.negsum([])
    for b in reversed(range((abs(z)-1).bit_length())):
        subset = [signed[j][1 if d > 0 else -1][0] for j, d in enumerate(ds)
                  if (abs(d) >> b) & 1]
        acc = ss.add([ss.double(acc)] + subset)
    ss.rows[0] = {acc}
    assert exact_eliminate(ss.literal()) == h
    print(f"  encoded {h} at order {len(ss.rows)}")


if __name__ == "__main__":
    for s, p, first in [(16, 3, 1), (16, 3, 5), (16, 5, 1), (16, 7, 3), (64, 3, 1)]:
        sys, pos, signed, z = construct(s, p, first)
        if s == 16 and p == 3:
            limit = abs(z)**(p+1)
            for h in (0, 1, -113, limit-1, -(limit//3)):
                encode(sys, signed, z, h)
