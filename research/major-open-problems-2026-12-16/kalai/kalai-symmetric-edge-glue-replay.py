from itertools import product

def face_vector(n, edges):
    tree, seen = [], {0}
    while len(seen) < n:
        u, v = next((u, v) if u in seen else (v, u)
                    for u, v in edges if (u in seen) != (v in seen))
        tree.append((u, v))
        seen.add(v)
    faces = set()
    for signs in product((-1, 1), repeat=n - 1):
        h = [0] * n
        for (u, v), s in zip(tree, signs):
            h[v] = h[u] + s
        if any(abs(h[u] - h[v]) != 1 for u, v in edges):
            continue
        a = frozenset((u, v) if h[u] < h[v] else (v, u) for u, v in edges)
        faces |= {a} | {a & f for f in faces}
    result = [0] * n
    for f in faces:
        parts = [{i} for i in range(n)]
        for u, v in f:
            a = next(p for p in parts if u in p)
            b = next(p for p in parts if v in p)
            if a != b:
                parts.remove(a)
                parts.remove(b)
                parts.append(a | b)
        result[len(parts) - 1] += 1
    return tuple(result)

cycle = [(i, j) for i in range(3) for j in range(3, 6) if j != i+3]
assert face_vector(6, cycle) == (20, 90, 120, 60, 12, 1)
assert face_vector(6, cycle + [(0, 3)]) == (18, 72, 102, 60, 14, 1)
print(face_vector(6, cycle), face_vector(6, cycle + [(0, 3)]))
