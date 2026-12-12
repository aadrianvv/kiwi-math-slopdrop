"""First degree at which the symmetric growth polynomial of H_{2d+1}(Z/m)
differs from the growth series of H_{2d+1}(Z); predicted
min(ceil(m/2), ceil(2 sqrt m)).  Sanity check, both sides by BFS."""
from collections import deque, Counter


def spheres(d, m=None, R=None):
    o = (0,) * (2 * d + 1); D = {o: 0}; q = deque([o]); C = Counter({0: 1})
    while q:
        p = q.popleft()
        if R is not None and D[p] == R:
            continue
        for i in range(2 * d):
            for e in (-1, 1):
                v = list(p); v[i] += e
                if i >= d:
                    v[-1] += e * p[i - d]
                if m is not None:
                    v = [c % m for c in v]
                v = tuple(v)
                if v not in D:
                    D[v] = D[p] + 1; C[D[v]] += 1; q.append(v)
    return C


def c2s(m):  # least K with floor(K^2/4) >= m, i.e. ceil(2 sqrt m)
    K = 0
    while K * K // 4 < m:
        K += 1
    return K


for d, ms, R in [(1, range(2, 41), 22), (2, range(2, 9), 6)]:
    inf = spheres(d, R=R)
    for m in ms:
        fin = spheres(d, m=m)
        pred = min(-(-m // 2), c2s(m))
        assert pred <= R
        first = next(r for r in range(R + 1) if fin[r] != inf[r])
        assert first == pred, (d, m, first, pred)
print('ok')
