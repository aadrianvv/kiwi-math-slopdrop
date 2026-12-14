"""Integer-only tests for Tournament-Pfaffian-Interval.md.

Python 3.10+. Builds every sign in an actual Seidel tournament, extracts
equation coefficients from physical pairs and verifies them against the
literal system, then independently computes the latter's determinant and
inhomogeneous solution by sparse elimination and Bareiss elimination.
"""
from itertools import product


def bareiss(a):
    # Rows of a include a final right-hand-side column.
    n = len(a)
    sign = prev = 1
    for i in range(n-1):
        p = next(k for k in range(i, n) if a[k][i])
        if i != p:
            a[i], a[p] = a[p], a[i]
            sign *= -1
        row = a[i]
        t = row[i]
        for j in range(i+1, n):
            b = a[j]
            f = b[i]
            if not f and t == prev:
                continue
            for k in range(i+1, n+1):
                u = t*b[k]-f*row[k]
                assert u % prev == 0
                b[k] = u//prev
            b[i] = 0
        prev = t
    det = sign*a[-1][-2]
    x = [0]*n
    for i in reversed(range(n)):
        rhs = a[i][n]-sum(v*w for v, w in zip(a[i][i+1:n], x[i+1:]))
        assert rhs % a[i][i] == 0
        x[i] = rhs//a[i][i]
    return det, x


def solve(rows, k):
    # Input coordinate -1 is fixed to 1. Helpers use unit pivots.
    a = [row.copy() for row in rows[:k]]
    for i in reversed(range(k, len(rows))):
        assert rows[i][i] == 1
        for row in a:
            w = row.pop(i, 0)
            if w:
                for j, v in rows[i].items():
                    if j != i:
                        assert j < i
                        row[j] = row.get(j, 0)-w*v
    mat = [[row.get(j, 0) for j in range(k)] + [-row.get(-1, 0)] for row in a]
    det, x = bareiss(mat)
    assert det == 1
    def val(j):
        return 1 if j == -1 else x[j]
    for i in range(k, len(rows)):
        x.append(-sum(v*val(j) for j, v in rows[i].items() if j != i))
    assert all(sum(val(j)*v for j, v in row.items()) == 0 for row in rows)
    return x


def Q(i, j):
    return (-1)**((i & j).bit_count())


def construct():
    ids = list(product(range(8), range(2), range(4)))
    a = len(ids)
    assert a == 64
    k = a*4
    C = [[0, -1, 1, -1], [1, 0, -1, -1], [-1, 1, 0, -1], [1, 1, 1, 0]]
    def P(j, power):
        i, s, v = ids[j]
        return ids.index(((i+2*power) % 8, s, v))

    def entry(j, r):
        i, v, h = ids[P(j, -1)]
        m, w, l = ids[r]
        if (m-i) % 8 == 1:
            return Q(0, v)*Q(1, w)*C[h][l]
        if (i-m) % 8 == 1:
            return Q(1, v)*Q(0, w)*C[h][l]
        return 0
    K = [[entry(j, r) for r in range(a)] for j in range(a)]
    assert all(sum(K[j][r]*K[r][h] for r in range(a)) == -12*(j == P(h, 2))
               for j in range(a) for h in range(a))
    pi = [0, 2, 3, 1]
    eps = [1, 1, 1, -1]
    H = [[sum(Q(i, pi[h])*eps[h]*Q(h, j) for h in range(4))//2 for j in range(4)]
         for i in range(4)]
    assert set(sum(H, [])) == {-1, 1}
    rows = [{j: 1} for j in range(k)]

    def twice(terms):
        new = len(rows)
        row = {new: 1}
        for j, v in terms:
            assert j < new and j not in row and abs(v) == 1
            row[j] = -2*v
        rows.append(row)
        return new

    tau = [twice((4*j+v, 1) for v in range(4)) for j in range(a)]
    powers = [-1]
    copy = []
    for j in range(a):
        u = P(j, -2)
        y = twice((4*u+v, Q(1, v)) for v in range(4))
        for _ in range(3):
            y = twice([(y, 1)])
        y2 = twice([(y, 1)])
        # -2*(8+16)*(2Y) = -96 Y.
        powers.append(twice([(y, -1), (y2, -1)]))
        copy.append(twice([(y, -1), (y2, -1)]))
    for j in range(a):
        for v in range(4):
            row = rows[4*j+v]
            row[powers[P(j, 2)]] = -2*Q(1, v)
            for r in range(a):
                if K[j][r]:
                    row.update({4*r+y: -2*K[j][r]*H[v][y] for y in range(4)})
                    if not v:
                        row[tau[r]] = 2*K[j][r]
                    row[copy[r]] = 2*Q(1, v)*eps[3]*K[j][r]
    return rows, k, powers


def tournament(rows, signs):
    # Store every game as a bit; entry i,j is +1 if the bit is 1, else -1.
    m = len(rows)
    n = 2*m+2
    f, g = 2*m, 2*m+1
    a = [bytearray(n) for _ in range(n)]
    def edge(i, j, s):
        assert i != j and abs(s) == 1
        a[i][j], a[j][i] = int(s > 0), int(s < 0)

    for i in range(m):
        edge(2*i, 2*i+1, 1)
        for j in range(i):
            x, y = rows[i].get(j, 0), rows[j].get(i, 0)
            assert not x*y
            if x:
                s, t = x//2, -x//2
                top, bottom = (s, s), (t, t)
            elif y:
                top = bottom = (-y//2, y//2)
            else:
                top = bottom = (1, 1)
            for offset, line in enumerate((top, bottom)):
                edge(2*i+offset, 2*j, line[0])
                edge(2*i+offset, 2*j+1, line[1])
        rho = rows[i].get(-1, 0)
        edge(2*i, f, 1 if rho >= 0 else -1)
        edge(2*i+1, f, 1 if rho <= 0 else -1)
        edge(2*i, g, signs[i])
        edge(2*i+1, g, signs[i])
    edge(f, g, 1)

    # Read back using just the signs, with the correct zero diagonal.
    for i in range(n):
        assert not a[i][i] and all(a[i][j]+a[j][i] == 1 for j in range(i))
    out = []
    for i in range(m):
        aa, bb = a[2*i], a[2*i+1]
        r = {}
        for j in range(m):
            x = 2*(aa[2*j]-bb[2*j]) + (i == j)
            y = 2*(aa[2*j+1]-bb[2*j+1]) - (i == j)
            assert x == y   # zero pairing of the two differences
            if x:
                r[j] = x
        if aa[f] != bb[f]:
            r[-1] = 2*(aa[f]-bb[f])
        assert aa[g] == bb[g]
        out.append(r)
    assert out == rows
    return n, out, [2*a[2*i][g]-1 for i in range(m)]


if __name__ == "__main__":
    base, k, powers = construct()
    z = -768
    x = solve(base, k)
    assert all(x[j] == z**i for i, j in enumerate(powers[1:], 1))
    print("det U = 1, all 64 powers checked; final bits =", abs(x[powers[-1]]).bit_length())
    for h in [0, (abs(z)**64-1)//7]:
        rows = [r.copy() for r in base]
        digits = []
        w = h
        for j in range(64):
            w, bit = divmod(w, abs(z))
            digits.append((-1)**j*bit)
        assert not w
        acc = len(rows)
        rows.append({acc: 1})
        for b in reversed(range(abs(z).bit_length())):
            new = len(rows)
            row = {new: 1, acc: -2}
            for j, d in enumerate(digits):
                if abs(d) >> b & 1:
                    row[powers[j]] = -2 if d > 0 else 2
            rows.append(row)
            acc = new
        positive = len(rows)
        for j in range(k, acc):
            aux = rows[j].copy()
            aux[len(rows)] = aux.pop(j)
            rows.append(aux)
        n, out, signs = tournament(rows, [1]*positive + [-1]*(len(rows)-positive))
        sol = solve(out, k)
        assert sol[acc] == 2*h
        assert all(sum(sol[j:j+4]) == 0 for j in range(0, k, 4))
        a = 1+sum(s*t for s, t in zip(signs, sol))
        assert a == 1+2*h
        print(f"order={n}, games={n*(n-1)//2}, Pfaffian magnitude={a}")
