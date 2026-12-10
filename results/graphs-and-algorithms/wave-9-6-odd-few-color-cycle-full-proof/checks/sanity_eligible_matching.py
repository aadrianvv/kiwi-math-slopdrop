#!/usr/bin/env python3
"""SANITY-ONLY check for Wave 9.6 (odd cycles with at most two colour changes).

Independent implementation (verification campaign, 2026-12).  It does NOT
prove anything asymptotic; it probes the finite shadow of the *matching
theorem* of Section 1 of PROOF.md:

  every 3-edge-coloured complete graph K_r has a matching of about r/3 edges
  inside an *eligible* subgraph (a nonbipartite monochromatic component, or
  the union of two intersecting monochromatic components of different
  colours whose union is nonbipartite).

What it does (standard library only):
  1. validates the Edmonds blossom matching routine against brute force;
  2. checks that the source's lower-bound template (three parts of size q,
     part X red inside, Y green inside, Z blue inside, joins coloured as in
     Allen et al. Section 3) has largest eligible matching exactly q = r/3,
     i.e. the 1/3 of the matching theorem cannot be improved;
  3. exhaustively computes the minimum over all 3-colourings of K_r, r <= 5
     (tiny cases, where cliques of size <= 2 are bipartite; reported only);
  4. samples 20000 random blow-ups of random 3-coloured templates K_p with
     coloured loops (p <= 5, each part a monochromatic clique of 3..8
     vertices) -- the structured colourings to which the proof reduces --
     and asserts the eligible matching is >= floor(r/3) - 1;
  5. runs short seeded simulated-annealing searches over unstructured
     colourings of K_r, r in {9, 12, 15} (a weak search, reported).

Expected: the template attains r/3 exactly and no sampled colouring falls
below floor(r/3) - 1 (observed worst: r/3 - 1/3).
"""
import itertools
import random
import sys


def max_matching(n, adj):
    """Maximum matching size in a general graph (Edmonds' blossom algorithm)."""
    match = [-1] * n

    def find_path(root):
        used = [False] * n
        p = [-1] * n
        base = list(range(n))
        used[root] = True
        q = [root]
        qi = 0

        def lca(a, b):
            seen = [False] * n
            while True:
                a = base[a]
                seen[a] = True
                if match[a] == -1:
                    break
                a = p[match[a]]
            while True:
                b = base[b]
                if seen[b]:
                    return b
                b = p[match[b]]

        def mark_path(v, b, child, blossom):
            while base[v] != b:
                blossom[base[v]] = blossom[base[match[v]]] = True
                p[v] = child
                child = match[v]
                v = p[match[v]]

        while qi < len(q):
            v = q[qi]
            qi += 1
            for to in adj[v]:
                if base[v] == base[to] or match[v] == to:
                    continue
                if to == root or (match[to] != -1 and p[match[to]] != -1):
                    cb = lca(v, to)
                    blossom = [False] * n
                    mark_path(v, cb, to, blossom)
                    mark_path(to, cb, v, blossom)
                    for i in range(n):
                        if blossom[base[i]]:
                            base[i] = cb
                            if not used[i]:
                                used[i] = True
                                q.append(i)
                elif p[to] == -1:
                    p[to] = v
                    if match[to] == -1:
                        return to, p
                    used[match[to]] = True
                    q.append(match[to])
        return -1, p

    size = 0
    for v in range(n):
        if match[v] == -1:
            for w in adj[v]:
                if match[w] == -1:
                    match[v] = w
                    match[w] = v
                    size += 1
                    break
    for v in range(n):
        if match[v] == -1:
            end, p = find_path(v)
            if end != -1:
                size += 1
                while end != -1:
                    pv = p[end]
                    ppv = match[pv]
                    match[end] = pv
                    match[pv] = end
                    end = ppv
    return size


def colour_components(n, col, c):
    """Components of colour c (only those with >= 1 edge) and bipartiteness."""
    comp = [-1] * n
    side = [0] * n
    comps, bip = [], []
    for s in range(n):
        if comp[s] != -1:
            continue
        k = len(comps)
        comp[s] = k
        stack, verts, ok = [s], [s], True
        while stack:
            v = stack.pop()
            for w in range(n):
                if w != v and col[v][w] == c:
                    if comp[w] == -1:
                        comp[w] = k
                        side[w] = side[v] ^ 1
                        stack.append(w)
                        verts.append(w)
                    elif side[w] == side[v]:
                        ok = False
        comps.append(verts)
        bip.append(ok)
    return comps, bip


def bipartite(adj, verts):
    side = {}
    for s in verts:
        if s in side:
            continue
        side[s] = 0
        st = [s]
        while st:
            v = st.pop()
            for w in adj[v]:
                if w not in side:
                    side[w] = side[v] ^ 1
                    st.append(w)
                elif side[w] == side[v]:
                    return False
    return True


def eligible_matching(n, col, q=3):
    """Largest matching contained in an eligible subgraph."""
    info = [colour_components(n, col, c) for c in range(q)]
    cands = [(c, k) for c in range(q) for k, vs in enumerate(info[c][0]) if len(vs) >= 2]
    best = 0

    def add_edges(c, k, adj):
        vs = info[c][0][k]
        for v in vs:
            for w in vs:
                if v < w and col[v][w] == c:
                    adj[v].add(w)
                    adj[w].add(v)

    for c, k in cands:
        if not info[c][1][k] and len(info[c][0][k]) // 2 > best:
            adj = [set() for _ in range(n)]
            add_edges(c, k, adj)
            best = max(best, max_matching(n, adj))
    for i in range(len(cands)):
        c1, k1 = cands[i]
        s1 = set(info[c1][0][k1])
        for j in range(i + 1, len(cands)):
            c2, k2 = cands[j]
            if c2 == c1:
                continue
            s2 = info[c2][0][k2]
            if not s1.intersection(s2):
                continue
            union = s1.union(s2)
            if len(union) // 2 <= best:
                continue
            adj = [set() for _ in range(n)]
            add_edges(c1, k1, adj)
            add_edges(c2, k2, adj)
            if info[c1][1][k1] and info[c2][1][k2] and bipartite(adj, list(union)):
                continue
            best = max(best, max_matching(n, adj))
    return best


def brute_matching(edges):
    best = 0

    def rec(i, used, cnt):
        nonlocal best
        best = max(best, cnt)
        for j in range(i, len(edges)):
            a, b = edges[j]
            if a not in used and b not in used:
                used.add(a)
                used.add(b)
                rec(j + 1, used, cnt + 1)
                used.discard(a)
                used.discard(b)

    rec(0, set(), 0)
    return best


def template(q):
    """Allen et al. Section 3 template without W: X red inside, Y green, Z blue;
    Y-Z red, X-Z green, X-Y blue (colours 0,1,2)."""
    n = 3 * q
    part = [i // q for i in range(n)]
    col = [[-1] * n for _ in range(n)]
    inside = {0: 0, 1: 1, 2: 2}
    join = {frozenset((1, 2)): 0, frozenset((0, 2)): 1, frozenset((0, 1)): 2}
    for a in range(n):
        for b in range(n):
            if a != b:
                pa, pb = part[a], part[b]
                col[a][b] = inside[pa] if pa == pb else join[frozenset((pa, pb))]
    return n, col


def all_colourings_min(r):
    pairs = list(itertools.combinations(range(r), 2))
    best = None
    for cols in itertools.product(range(3), repeat=len(pairs)):
        if cols[0] != 0:  # colour symmetry: first edge colour 0
            continue
        col = [[-1] * r for _ in range(r)]
        for (a, b), c in zip(pairs, cols):
            col[a][b] = col[b][a] = c
        v = eligible_matching(r, col)
        best = v if best is None else min(best, v)
    return best


def random_blowup(r, rng):
    """Random blow-up of a random 3-coloured template K_p with coloured loops."""
    p = rng.randint(2, 5)
    part = [rng.randrange(p) for _ in range(r)]
    tc = [[rng.randrange(3) for _ in range(p)] for _ in range(p)]
    col = [[-1] * r for _ in range(r)]
    for a in range(r):
        for b in range(a + 1, r):
            x, y = sorted((part[a], part[b]))
            col[a][b] = col[b][a] = tc[x][y]
    return col


def local_search(r, rng, steps, start):
    """Simulated annealing on single-edge recolourings, minimising the
    largest eligible matching."""
    if start == "random":
        col = [[-1] * r for _ in range(r)]
        for a in range(r):
            for b in range(a + 1, r):
                col[a][b] = col[b][a] = rng.randrange(3)
    else:
        col = random_blowup(r, rng)
    cur = eligible_matching(r, col)
    best = cur
    for step in range(steps):
        temp = 0.6 * (1 - step / steps) + 0.05
        a, b = rng.sample(range(r), 2)
        old = col[a][b]
        new = rng.choice([c for c in range(3) if c != old])
        col[a][b] = col[b][a] = new
        val = eligible_matching(r, col)
        if val <= cur or rng.random() < pow(2.718281828, -(val - cur) / temp):
            cur = val
            best = min(best, cur)
        else:
            col[a][b] = col[b][a] = old
    return best


def main():
    rng = random.Random(20261210)
    for _ in range(700):
        n = rng.randint(1, 10)
        p = rng.random()
        edges = [(a, b) for a in range(n) for b in range(a + 1, n) if rng.random() < p]
        adj = [set() for _ in range(n)]
        for a, b in edges:
            adj[a].add(b)
            adj[b].add(a)
        assert max_matching(n, adj) == brute_matching(edges)
    print("blossom matches brute force on 700 random graphs")

    for q in range(3, 8):  # q >= 3 so that the inner cliques contain triangles
        n, col = template(q)
        v = eligible_matching(n, col)
        print(f"template q={q}: r={n} largest eligible matching {v} (r/3 = {q})")
        assert v == q

    for r in range(2, 6):
        print(f"exhaustive r={r}: min largest eligible matching = {all_colourings_min(r)}")

    # Random blow-ups of random coloured templates K_p (p <= 5, every part a
    # monochromatic clique of size 3..8): these are exactly the structured
    # colourings (split / three-component patterns) the proof reduces to.
    worst = None
    for _ in range(20000):
        p = rng.randint(2, 5)
        sizes = [rng.randint(3, 8) for _ in range(p)]
        tc = [[rng.randrange(3) for _ in range(p)] for _ in range(p)]
        part = [i for i in range(p) for _ in range(sizes[i])]
        r = len(part)
        col = [[-1] * r for _ in range(r)]
        for a in range(r):
            for b in range(a + 1, r):
                x, y = sorted((part[a], part[b]))
                col[a][b] = col[b][a] = tc[x][y]
        v = eligible_matching(r, col)
        assert v >= r // 3 - 1, ("blow-up well below r/3", sizes, tc, v)
        if worst is None or v - r / 3 < worst[0]:
            worst = (v - r / 3, v, r, sizes)
    print(f"20000 template blow-ups: worst (matching - r/3) = {worst[0]:.3f} "
          f"(matching {worst[1]}, r = {worst[2]}, part sizes {worst[3]})")

    # Unstructured colourings: short simulated-annealing runs (weak search;
    # reported only, it typically stays well above r/3).
    for r in (9, 12, 15):
        found = min(local_search(r, rng, 3000, "random" if i % 2 else "blowup") for i in range(4))
        print(f"annealing r={r}: smallest largest-eligible-matching found {found} (r/3 = {r/3:.2f})")
        assert found >= r // 3 - 1
    print("SANITY-ONLY check passed")


if __name__ == "__main__":
    sys.exit(main())
