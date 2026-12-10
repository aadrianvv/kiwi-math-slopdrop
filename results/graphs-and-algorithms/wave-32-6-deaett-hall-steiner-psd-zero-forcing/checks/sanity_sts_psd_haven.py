#!/usr/bin/env python3
"""SANITY-ONLY check for Wave 32.6 (Z+ and treewidth of Steiner triple
system incidence graphs).  Independent implementation (verification
campaign, 2026-12), standard library only.

For Steiner triple systems built by Stinson's hill-climbing algorithm
(seeded, so reproducible) it checks:

  1. upper bound: for EVERY pair of points x, y, the set of all other
     v-2 points is a PSD zero forcing set of the incidence graph G
     (v = 7, 9, 13, 15, 19, 21);
  2. lower bound, exhaustively for v = 7 and v = 9: no set of at most v-3
     vertices of G is PSD forcing, so Z+(G) = v-2 there (independent of the
     tw <= Z+ citation; agrees with Deaett-Hall Table 5.1);
  3. the haven of PROOF.md, exhaustively for v = 7 and v = 9: for every
     vertex set S with |S| <= v-2 the selection rule of the proof returns a
     component of G-S, and beta(S) is contained in beta(S - {s}) for every
     s in S (all admissible choices at |S| = v-2 are tried); the same is
     tested on random sets S for v = 13 and v = 15.
"""
import itertools
import random


def stinson_sts(v, rng):
    """Random STS(v) by Stinson's hill-climbing (v = 1, 3 mod 6)."""
    while True:
        partner = {}          # (x, y) -> z  for live blocks
        live = [set(range(v)) - {x} for x in range(v)]  # points not yet paired with x
        blocks = set()
        nb = v * (v - 1) // 6
        steps = 0
        while len(blocks) < nb and steps < 200000:
            steps += 1
            cand = [x for x in range(v) if live[x]]
            x = rng.choice(cand)
            y, z = rng.sample(sorted(live[x]), 2) if len(live[x]) >= 2 else (None, None)
            if y is None:
                continue
            if z in live[y]:
                blk = frozenset((x, y, z))
                blocks.add(blk)
                for a, b in itertools.permutations(blk, 2):
                    live[a].discard(b)
                    partner[(a, b)] = blk
            else:
                old = partner[(y, z)]
                w = next(iter(old - {y, z}))
                blocks.discard(old)
                for a, b in itertools.permutations(old, 2):
                    live[a].add(b)
                    partner.pop((a, b), None)
                blk = frozenset((x, y, z))
                blocks.add(blk)
                for a, b in itertools.permutations(blk, 2):
                    live[a].discard(b)
                    partner[(a, b)] = blk
        if len(blocks) == nb:
            bl = sorted(tuple(sorted(b)) for b in blocks)
            assert all(sum(1 for b in bl if x in b and y in b) == 1
                       for x, y in itertools.combinations(range(v), 2))
            return bl


def incidence_graph(v, blocks):
    """Vertices 0..v-1 are points, v..v+b-1 are blocks."""
    n = v + len(blocks)
    adj = [set() for _ in range(n)]
    for i, blk in enumerate(blocks):
        for p in blk:
            adj[p].add(v + i)
            adj[v + i].add(p)
    return adj


def components(adj, alive):
    seen, comps = set(), []
    for s in alive:
        if s in seen:
            continue
        comp, st = {s}, [s]
        seen.add(s)
        while st:
            x = st.pop()
            for y in adj[x]:
                if y in alive and y not in seen:
                    seen.add(y)
                    comp.add(y)
                    st.append(y)
        comps.append(frozenset(comp))
    return comps


def psd_closure(adj, blue):
    n = len(adj)
    blue = set(blue)
    changed = True
    while changed:
        changed = False
        white = set(range(n)) - blue
        for comp in components(adj, white):
            for u in list(blue):
                nbrs = adj[u] & comp
                if len(nbrs) == 1:
                    w = next(iter(nbrs))
                    if w not in blue:
                        blue.add(w)
                        changed = True
    return blue


def haven_choices(v, adj, S):
    """All components the proof allows as beta(S)."""
    n = len(adj)
    alive = set(range(n)) - set(S)
    comps = components(adj, alive)
    pts = [c & set(range(v)) for c in comps]
    t = sum(len(p) for p in pts)
    if len(S) <= v - 3:
        good = [c for c, p in zip(comps, pts) if len(p) >= t - 1 and len(p) >= 1]
        assert len(good) == 1, ("no unique dominant component", S)
        return good
    big = [c for c, p in zip(comps, pts) if len(p) >= 2]
    if big:
        return big
    # exceptional case: t surviving points in distinct components
    assert t == 3, ("exceptional case with t != 3", S, t)
    return [c for c, p in zip(comps, pts) if len(p) == 1]


def check_haven_set(v, adj, S, cache):
    S = frozenset(S)
    if S not in cache:
        cache[S] = haven_choices(v, adj, S)
    for beta in cache[S]:
        for s in S:
            T = S - {s}
            if T not in cache:
                cache[T] = haven_choices(v, adj, T)
            # for |T| <= v-3 the choice is unique
            assert beta <= cache[T][0], ("monotonicity fails", S, s)


def main():
    rng = random.Random(326)
    systems = {v: stinson_sts(v, rng) for v in (7, 9, 13, 15, 19, 21)}
    for v, blocks in systems.items():
        adj = incidence_graph(v, blocks)
        n = len(adj)
        for x, y in itertools.combinations(range(v), 2):
            assert len(psd_closure(adj, set(range(v)) - {x, y})) == n
        print(f"v={v}: all {v*(v-1)//2} sets 'points minus two' are PSD forcing (n={n})")

    for v in (7, 9):
        adj = incidence_graph(v, systems[v])
        n = len(adj)
        cnt = 0
        for k in range(0, v - 2):
            for B in itertools.combinations(range(n), k):
                cnt += 1
                assert len(psd_closure(adj, B)) < n, ("small PSD forcing set", B)
        print(f"v={v}: none of the {cnt} vertex sets of size <= v-3 is PSD forcing -> Z+ = {v-2}")
        cache = {}
        tot = 0
        for k in range(0, v - 1):
            for S in itertools.combinations(range(n), k):
                check_haven_set(v, adj, S, cache)
                tot += 1
        print(f"v={v}: haven of order v-1 verified on all {tot} sets |S| <= v-2")

    for v in (13, 15):
        adj = incidence_graph(v, systems[v])
        n = len(adj)
        cache = {}
        for _ in range(4000):
            k = rng.randint(0, v - 2)
            # bias towards deleting points, where the haven is tight
            npts = rng.randint(0, min(k, v))
            S = set(rng.sample(range(v), npts)) | set(rng.sample(range(v, n), k - npts))
            check_haven_set(v, adj, S, cache)
        print(f"v={v}: haven rule verified on 4000 random sets")
    print("SANITY-ONLY check passed")


if __name__ == "__main__":
    main()
