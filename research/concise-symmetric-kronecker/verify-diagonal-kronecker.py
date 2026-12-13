#!/usr/bin/env python3
"""Exact finite checks of the diagonal Kronecker reduction; Python standard library.

Checks the image labels, not a direct character sum for the very large image
partitions.  Active fragments are counted by an independent labeled coloring DP.
"""
from functools import lru_cache
from itertools import product, permutations


def variables(C):
    return sorted(set(i for clause in C for i in clause))


def counts(C):
    V = variables(C)
    solutions = []
    for bits in product(range(2),repeat=len(V)):
        state = dict(zip(V,bits))
        if all(sum(state[i] for i in Q) == 1 for Q in C):
            solutions.append(state)
    return solutions


def clone(C):
    copies = {v:[] for v in variables(C)}
    R = []
    at = 0
    for Q in C:
        row = []
        for v in Q:
            copies[v].append(at)
            row.append(at)
            at += 2
        R.append(tuple(row))
    for cycle in copies.values():
        for i,j in zip(cycle,cycle[1:]+cycle[:1]):
            R.extend([(i,i+1),(i+1,j)])
    return R


def prism(d):
    n = 4*d
    edges = [(i+n*a, (i+1)%n+n*a) for a in range(2) for i in range(n)]
    edges += [(i,i+n) for i in range(n)]
    # Orient from the black endpoint to the white endpoint.
    return [(u,v) if (u%n+u//n)%2 == 0 else (v,u) for u,v in edges]


def active_count(d):
    # Assign colors to incident edges at original vertices and twins;
    # reject collisions at the subdivision vertices using occupancy masks.
    n = 4*d
    edges = prism(d)
    rows = []
    for j in range(n):
        for v in (j,j+n):
            S = tuple(i for i,e in enumerate(edges) if v in e)
            assert len(S) == 3
            rows.append(S)
            if v == edges[S[0]][0]:
                rows.append(S)  # twin
    assert len(rows) == len(edges)

    @lru_cache(None)
    def visit(i,masks):
        if i == len(rows):
            assert all(x == 7 for x in masks)
            return 1
        total = 0
        for perm in permutations((1,2,4)):
            if any(masks[j]&a for j,a in zip(rows[i],perm)):
                continue
            new = list(masks)
            for j,a in zip(rows[i],perm):
                new[j] |= a
            total += visit(i+1,tuple(new))
        return total

    return visit(0,(0,)*len(edges))


def check_labels(Psi):
    # Work directly with the specialized integers, never with a genericity oracle.
    def params():
        x = 1
        while True:
            yield x
            x *= 1000

    free = params()
    ports = []
    for _ in Psi:
        p = [next(free) for _ in range(3)]
        ports.append(p+[-sum(p)])
    labels = [x for P in ports for x in P]
    targets = [1]*len(labels)
    wanted = set()

    for variable in variables(Psi):
        incident = [p for Q,P in zip(Psi,ports) if variable in Q for p in P]
        d = len(incident)//4
        assert d in (2,3)
        E = prism(d)
        black = sorted({u for u,v in E})
        P = dict(zip(black,incident))
        n = 8*d
        # The right vertex corresponding to edge i has index n+i.
        H = [(u,n+i) for i,e in enumerate(E) for u in e]
        V = n+len(E)
        adj = [[] for _ in range(V)]
        for i,(u,v) in enumerate(H):
            adj[u].append(i)
            adj[v].append(i)
        tree = {}
        order = [0]
        seen = {0}
        for u in order:
            for i in adj[u]:
                v = sum(H[i])-u
                if v not in seen:
                    tree[v] = i
                    seen.add(v)
                    order.append(v)
        assert len(order) == V
        wt = [0]*len(H)
        for i in sorted(set(range(len(H)))-set(tree.values())):
            wt[i] = next(free)
        fixed = [0]*n+[P[u] for u,v in E]
        for u in reversed(order[1:]):
            wt[tree[u]] = -fixed[u]-sum(wt[i] for i in adj[u])
        for u in range(V):
            tri = [wt[i] for i in adj[u]]
            if u >= n:
                tri.append(fixed[u])
            assert len(set(tri)) == 3 and sum(tri) == 0
            wanted.update(permutations(tri))
        labels.extend(wt)
        targets.extend([2]*len(wt))

    values = set(labels)
    assert 0 not in values and len(values) == len(labels)
    assert sum(x*t for x,t in zip(labels,targets)) == 0
    # Exhaustive: the third entry of a zero triple must be -x-y.
    actual = {(x,y,-x-y) for x in values for y in values if -x-y in values}
    assert wanted == actual
    # Count negative ordered triples by monotone two-pointer sweeps.
    eta = []
    D = len(labels)
    ordered = sorted(labels)
    for x,t in sorted(zip(labels,targets)):
        j = D
        row = t
        for y in ordered:
            while j and x+y+ordered[j-1] >= 0:
                j -= 1
            row += j
        eta.append(row)
    assert min(eta)>0 and all(x>y for x,y in zip(eta,eta[1:]))
    assert sum(eta) <= D**3
    return D,len(actual)


def check_system(C,W):
    m,h = len(C),sum(map(len,C))
    Psi = clone(C)
    A = counts(C)
    B = counts(Psi)
    assert len(A) == len(B)
    for s in B:
        assert sum(s[2*i] for i in range(h)) == m
        assert sum(s[2*i+1] for i in range(h)) == h-m
    weighted = sum(W[3]**sum(s[2*i] for i in range(h)) *
                   W[2]**sum(s[2*i+1] for i in range(h)) for s in B)
    assert weighted == len(A)*W[3]**m*W[2]**(h-m)
    return check_labels(Psi)


def check_gate():
    # Variables (u,not-u,v,not-v,w,not-w,t00,t01,t10,t11).
    for table in product((0,1), repeat=4):
        C = [(0,1),(2,3),(4,5),(6,7,8,9),(1,8,9),(3,7,9),
             (5,)+tuple(6+i for i,b in enumerate(table) if b)]
        S = counts(C)
        assert sorted((s[0],s[2],s[4]) for s in S) == [
            (i,j,table[2*i+j]) for i,j in product((0,1),repeat=2)]
        for which in (0,1):
            D = C+[(4,),(which,)]
            assert len(counts(D)) == sum(table[2*(1-which):2*(1-which)+2])


if __name__ == "__main__":
    check_gate()
    W = {d:active_count(d) for d in (2,3)}
    assert all(W[d] == 2**(4*d)*(2**(4*d)+8) for d in W)
    print("All 16 gates and both selectors; active counts",W,flush=True)
    examples = [[(0,)],[(0,1)],[(0,1,2)],[(0,0)],[(0,1),(1,2)],
                [(0,1),(1,2),(2,0)],[(0,1),(0,1)],[(0,),(1,),(0,1)],
                [(0,1,2),(0,2)],[(0,1,2),(0,1,2)],[(0,1,2,3),(0,2)]]
    results = [check_system(C,W) for C in examples]
    print(len(results),"systems including satisfiable and unsatisfiable; largest",
          max(results),"labels and ordered zero triples")

