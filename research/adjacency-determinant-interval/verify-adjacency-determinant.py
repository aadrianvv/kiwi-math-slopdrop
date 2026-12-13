"""Integer-only replay for Adjacency-Determinant-Interval.md.

Run python3 -u verify-adjacency-determinant.py. Builds literal adjacency graphs,
eliminates helper vertices by unit edge pivots, and takes the determinant of
the remaining physical matrix by Bareiss elimination. No Walsh transform,
paired-coordinate basis change or kernel determinant identity is used by this
determinant computation. The runs can take a few minutes on a slow machine.
"""
from itertools import product


def bareiss(a):
    sign = previous = 1
    n = len(a)
    for i in range(n-1):
        ip = next((k for k in range(i, n) if a[k][i]), None)
        if ip is None:
            return 0
        if ip != i:
            a[ip], a[i] = a[i], a[ip]
            sign *= -1
        row = a[i]
        p = row[i]
        for k in range(i + 1, n):
            other = a[k]
            f = other[i]
            if f == 0 and p == previous:
                continue
            for j in range(i + 1, n):
                v = p * other[j] - f * row[j]
                assert v % previous == 0
                other[j] = v // previous
            other[i] = 0
        previous = p
    return sign * a[-1][-1]


def determinant(adj, pairs):
    # Sparse symmetric Schur step on [0 1; 1 b], determinant -1.
    mat = {i: {j: 1 for j in a} for i, a in enumerate(adj)}

    def push(i, j, v):
        row = mat[i]
        row[j] = row.get(j, 0) + v
        if not row[j]:
            del row[j]

    for r, c in reversed(pairs):
        row, col = mat.pop(r), mat.pop(c)
        assert r not in row and row.pop(c) == col.pop(r) == 1
        b = col.pop(c, 0)
        for i in row:
            del mat[i][r]
        for i in col:
            del mat[i][c]
        for i, x in row.items():
            if b:
                for j, y in row.items():
                    push(i, j, b*x*y)
            for j, y in col.items():
                push(i, j, -x*y)
                push(j, i, -x*y)
    idx = sorted(mat)
    reduced = [[mat[i].get(j, 0) for j in idx] for i in idx]
    return (-1)**len(pairs) * bareiss(reduced)


def walsh(x, y):
    return 1 - 2*((x & y).bit_count() % 2)


class Check:
    # s=4, d=2, p=3 give an actual full parameter set with both feedback
    # steps and all orientation layers. The prime is not a Q=1 shortcut.
    def __init__(self, even):
        s, d, p = 4, 2, 3
        self.even = even
        b = 2*d + 4
        layers = list(product(range(b), range(d), range(p+1)))
        a = len(layers)
        k = s * a
        self.k = k
        P = [[0 if j == i else 1 if i == p else -1 if j == p
              else 1 if (i-j) % p == 1 else -1 for j in range(p+1)]
             for i in range(p+1)]

        def entry(I, J):
            l, u, i = I
            m, v, j = J
            if (l-m) % b == 1:
                return walsh(0, u)*walsh(1, v)*P[i][j]
            if (m-l) % b == 1:
                return walsh(1, u)*walsh(0, v)*P[i][j]
            return 0

        K = [[entry(i, j) for j in layers] for i in layers]
        for i in range(a):
            for j in range(a):
                assert sum(K[i][h]*K[h][j] for h in range(a)) == (-12 if i == j else 0)

        # The multiplier of GF(4) acts on nonzero coordinates as (1 2 3).
        pi = [0, 2, 3, 1]
        eps = [1, 1, 1, -1]
        H = [[sum(walsh(v, pi[h])*eps[h]*walsh(h, w) for h in range(s)) // 2
              for w in range(s)] for v in range(s)]
        assert set(sum(H, [])) == {-1, 1}
        z = self.z = -96
        self.Z = abs(z)**a

        # Candidate kernel vector is used only to select digit edges.
        # It is checked against every literal equation, then set aside.
        modes = [[s*z**j for j in range(a)]]
        for e in [eps[1], eps[2]]:
            modes.append([2*e*sum(K[j][h]*modes[-1][h] for h in range(a))
                          for j in range(a)])
        main = [sum(walsh(r+1, v)*modes[r][j] for r in range(3)) // 4
                for j in range(a) for v in range(s)]
        self.val = main + [1]
        self.rows = [{} for _ in range(k)]
        w = k
        self.power = [w]
        for j in range(a):
            tmp = self.plus([4*j, 4*j+2])
            self.power.append(self.times(tmp, -48))
        assert [self.val[j] for j in self.power] == [z**j for j in range(a+1)]
        duplicate = [self.neg(self.neg(i)) for i in self.power]
        for j, (l, slot, h) in enumerate(layers):
            shifted = layers.index(((l+d//2+1) % b, slot, h))
            self.rows[4*shifted] = {4*j+v: 1 for v in range(s)}
            for v in range(1, s):
                row = {4*j+v: 1}
                for r in range(a):
                    if K[j][r]:
                        row.update({4*r+y: -K[j][r]*H[v][y] for y in range(s)})
                feed = [int(j == 0)] + [int(j == r+1) - eps[3]*K[j][r] for r in range(a)]
                for r, val in enumerate(feed):
                    v0 = -walsh(1, v)*val
                    if v0:
                        row[self.power[r]] = 1 if v0 > 0 else -1
                        if abs(v0) == 2:
                            row[duplicate[r]] = row[self.power[r]]
                self.rows[4*shifted+v] = row

        self.bits = []
        for j in (self.power[0], self.power[-1]):
            bits = []
            j = self.neg(self.neg(j))
            for _ in range(abs(z).bit_length()+1):
                bits.append({1: j, -1: self.neg(j)})
                j = self.double(j)
            self.bits.append(bits)

        if even:
            self.f = len(self.val)
            self.val.append(0)
            self.g = self.neg(self.f)
        self.r = r = len(self.rows)
        self.n = n = r + len(self.val)
        assert n == 2*r + 1 + even
        for row in self.rows:
            assert sum(v*self.val[i] for i, v in row.items()) == 0
        self.base = [set() for _ in range(n)]

        # Physical pair coordinates are vertices j and r+j. To make
        # (1,-1) the row basis vector, the positive sign uses vertex j.
        self.pairs = []
        for i, row in enumerate(self.rows):
            if i >= k:
                self.pairs.append((i, r + self.pivot[i-k]))
            for j, v in row.items():
                assert abs(v) == 1
                if i < k:
                    left = i if v == 1 else r+i
                else:
                    assert v == 1
                    left = i
                if j < k:
                    if i < k:
                        assert i != j and i not in self.rows[j]
                    self.edge(self.base, left, j)
                self.edge(self.base, left, r+j)
        phys = self.val[:k] + [0]*(r-k) + [0]*k + self.val[k:]
        self.F = sum(phys[i]*phys[j] for i, row in enumerate(self.base) for j in row)
        assert self.F % 2 == 0
        print(f"order={n}, edges before digits={sum(map(len,self.base))//2}, "
              f"main pairs={k}, helper pairs={len(self.pairs)}, Z bits={self.Z.bit_length()}")

    def minus(self, ids):
        if not hasattr(self, "pivot"):
            self.pivot = []
        j = len(self.val)
        assert len(set(ids)) == len(ids)
        self.val.append(-sum(self.val[h] for h in ids))
        self.rows.append({h: 1 for h in ids + [j]})
        self.pivot.append(j)
        return j

    def neg(self, i):
        return self.minus([i])

    def plus(self, ids):
        return self.neg(self.minus(ids))

    def double(self, i):
        return self.plus([i, self.neg(self.neg(i))])

    def times(self, i, k):
        a = i
        for bit in bin(abs(k))[3:]:
            a = self.double(a)
            if bit == "1":
                a = self.plus([a, i])
        return self.neg(a) if k < 0 else a

    @staticmethod
    def edge(adj, a, b):
        assert a != b and b not in adj[a] and a not in adj[b]
        adj[a].add(b)
        adj[b].add(a)

    def test(self, value, delta=0, inverse=False, loop=0):
        adj = [a.copy() for a in self.base]
        r, z = self.r, self.z
        h = (value - self.F)//2
        assert self.F + 2*h == value
        a = len(self.power)-1
        assert abs(h) < abs(z)**(2*a+1)
        rem = abs(h)
        for j in range(2*a+1):
            rem, m = divmod(rem, abs(z))
            bank, pos = (0, j) if j < a else (1, j-a)
            sign = (-1 if h < 0 else 1) * (-1 if z < 0 and j % 2 else 1)
            for b in range(m.bit_length()):
                if (m >> b) & 1:
                    self.edge(adj, r+self.power[pos], r+self.bits[bank][b][sign])
        assert rem == 0
        if self.even:
            self.edge(adj, r+self.f, r+self.g)
            if delta:
                self.edge(adj, r+self.f, r+self.power[0])
        assert all(i not in a for i, a in enumerate(adj))
        if loop:
            v = r + self.power[0]
            adj[v].add(v)
        goal = (-1)**r * ((-2*(value+loop) - delta) if self.even else (value+loop))
        result = determinant(adj, self.pairs)
        assert result == goal, (result, goal)
        print(f"  determinant checked: {result if abs(result)<1000 else str(result.bit_length())+' bits'}")
        if inverse:
            assert value == (0 if self.even else 2) and (not self.even or delta)
            # Changing one diagonal by 1 adds exactly its principal cofactor.
            v = r + self.power[-1]
            adj[v].add(v)
            changed = determinant(adj, self.pairs)
            factor = 2 if self.even else 1
            denom = 1 if self.even else 2
            assert (changed-result)*denom == result * factor*self.Z**2
            print(f"  inverse diagonal verified via independent cofactor ({(factor*self.Z**2//denom).bit_length()} bits)")


if __name__ == "__main__":
    odd = Check(False)
    odd.test(2, inverse=True)
    odd.test(-114, loop=1)
    even = Check(True)
    even.test(0, delta=1, inverse=True)
    even.test(-2*(even.Z**2 // 7))

