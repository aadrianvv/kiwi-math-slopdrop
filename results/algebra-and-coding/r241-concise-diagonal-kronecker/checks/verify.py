#!/usr/bin/env python3
"""Finite checks for the diagonal Kronecker construction. Python 3, standard library.

The sector table is evaluated twice: by semistandard tableaux, and independently
with class sums and the Murnaghan--Nakayama rule.  Small isolated sectors are
also checked directly by cubic character sums.  The graph checks construct
explicit kernel weights and test every unordered triple, including repetitions.
The sector table is used in the proof. Graph and residue checks are supplemental.
"""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import factorial, prod
from collections import Counter

cache = lru_cache(None)
TABLE = [
    (1, (2,), 1, 1),
    (2, (3,1), 2, 5),
    (3, (4,1,1), 3, 10),
    (3, (4,2), 1, 4),
    (3, (3,3), 1, 2),
    (8, (8,4,1,1,1,1), 5, 68),
    (10, (9,5,1,1,1,1,1,1), 5, 162),
]


@cache
def parts(n, h=None):
    if n == 0:
        return ((),)
    if h is None:
        h = n
    return tuple((a,)+rest for a in range(min(n,h), 0, -1)
                 for rest in parts(n-a, a))


@cache
def transpose(A):
    return tuple(sum(a >= j for a in A) for j in range(1, max(A,default=0)+1))


def contained(A, C):
    return len(A) <= len(C) and all(a <= c for a, c in zip(A,C))


@cache
def tableaux(A, B, C):
    if not contained(A,C) or not contained(B,C) or sum(A)+sum(B) != sum(C):
        return 0
    A = A+(0,)*(len(C)-len(A))
    cells = [(i,j) for i in range(len(C)) for j in range(C[i], A[i], -1)]
    values = {}
    counts = [0]*len(B)

    def visit(t):
        if t == len(cells):
            assert counts == list(B)
            return 1
        i,j = cells[t]
        low, high = values.get((i-1,j), -1)+1, values.get((i,j+1),len(B)-1)
        result = 0
        for z in range(low,high+1):
            if counts[z] >= B[z] or (z and counts[z] >= counts[z-1]):
                continue
            values[i,j] = z
            counts[z] += 1
            result += visit(t+1)
            counts[z] -= 1
        values.pop((i,j),None)
        return result

    return visit(0)


def tableau_entry(a, b, L, extra):
    A = transpose(a)
    if not extra:
        return tableaux(A,b,L)
    total = 0
    for i, n in enumerate(L):
        if i+1 < len(L) and L[i+1] == n:
            continue
        reduced = L[:i]+(n-1,)+L[i+1:]
        if not reduced[-1]:
            reduced = reduced[:-1]
        total += tableaux(A,b,reduced)
    return total


@cache
def ribbons(A, r):
    # All border strips of size r whose removal leaves a partition.
    out = []
    for B in parts(sum(A)-r):
        if not contained(B,A):
            continue
        cells = {(i,j) for i,a in enumerate(A)
                 for j in range(B[i] if i < len(B) else 0, a)}
        if any((i+1,j) in cells and (i,j+1) in cells and (i+1,j+1) in cells
               for i,j in cells):
            continue
        rows = len({i for i,j in cells})
        stack = [cells.pop()]
        while stack:
            i,j = stack.pop()
            for u in [(i+1,j),(i-1,j),(i,j+1),(i,j-1)]:
                if u in cells:
                    cells.remove(u)
                    stack.append(u)
        if not cells:
            out.append((B, (-1)**(rows-1)))
    return out


@cache
def chi(A, cycle):
    if not cycle:
        return int(not A)
    return sum(sign*chi(B,cycle[1:]) for B,sign in ribbons(A,cycle[0]))


@cache
def class_size(cycle):
    z = prod(a**m*factorial(m) for a,m in Counter(cycle).items())
    return factorial(sum(cycle))//z


@cache
def char_data(A, twist):
    return [(u,class_size(u)*chi(A,u)*((-1)**(sum(u)-len(u)) if twist else 1))
            for u in parts(sum(A)) if chi(A,u)]


@cache
def joined_chi(L, p, q, extra):
    cycles = p+q+((1,) if extra else ())
    return chi(L,tuple(sorted(cycles,reverse=True)))


def character_entry(a, b, L, extra):
    # Restrict [L] to S_|a| x S_|b| x S_extra and pair with
    # ([a] tensor sign) x [b] x trivial.  No LR tableaux, no Pieri step.
    val = sum(v*w*joined_chi(L,p,q,extra)
              for p,v in char_data(a,True)
              for q,w in char_data(b,False))
    denom = factorial(sum(a))*factorial(sum(b))
    assert val % denom == 0
    return val//denom


def evaluate(b, L, entry):
    P, Q = parts(b), parts(b-1)
    T = {(a,x):entry(a,x,L,False) for a in P for x in P}
    U = {(a,x):entry(a,x,L,True) for a in P for x in Q}
    W = {(x,a):entry(x,a,L,True) for x in Q for a in P}
    B = sum(T[a,x]*T[x,c]*T[c,a] for a in P for x in P for c in P)
    D = sum(T[a,x]*U[x,c]*W[c,a] for a in P for x in P for c in Q)
    return B,D


def isolated(b,L):
    # Scalar weights -2 (dimension 1), +1 (dimension d).
    # At -2 every pair except (+1,+1) is strictly negative in total;
    # at +1 only (-2,-2) is.  Apply the shift and sign twist of Lemma 1.
    d = len(L)
    eta = (1+2*d+b,)+tuple(x+1 for x in L)
    lam = transpose(eta)
    n = sum(lam)
    num = sum(class_size(c)*chi(lam,c)**3 for c in parts(n))
    assert num % factorial(n) == 0
    return num//factorial(n)


def prism(t):
    n = 2*t
    return ([(i+n*a,(i+1)%n+n*a) for a in (0,1) for i in range(n)]
            + [(i,i+n) for i in range(n)])


def graph_check(edges):
    # Delete the hub 0; give each non-tree edge one independent parameter.
    vertices = sorted(set(x for e in edges for x in e))
    def incident(v):
        return [i for i,e in enumerate(edges) if v in e]
    active = [i for i,e in enumerate(edges) if 0 not in e]
    root = vertices[1]
    order = [root]
    seen = {root}
    tree = {}
    for u in order:
        for i in incident(u):
            v = sum(edges[i])-u
            if v and v not in seen:
                tree[v] = i
                seen.add(v)
                order.append(v)
    assert len(order) == len(vertices)-1
    weight = [0]*len(edges)
    for j,i in enumerate(set(active)-set(tree.values())):
        weight[i] = 10**j
    for u in order[:0:-1]:
        weight[tree[u]] = -sum(weight[i] for i in incident(u))
    assert all(sum(weight[i] for i in incident(u)) == 0 for u in order)
    labels = [0]+[weight[i] for i in active]
    assert len(labels) == len(set(labels))
    allowed = {tuple(sorted(weight[i] for i in incident(u))) for u in order}
    allowed.add((0,0,0))
    actual = {t for t in combinations_with_replacement(sorted(labels),3) if not sum(t)}
    assert actual == allowed

    # Count labeled proper edge colorings by recursion, not transfer matrices.
    mask = [0]*len(vertices)
    def color(rest):
        if not rest:
            return 1
        u,v = max(rest, key=lambda e: bin(mask[e[0]]|mask[e[1]]).count("1"))
        total = 0
        for c in (1,2,4):
            if (mask[u]|mask[v]) & c:
                continue
            mask[u] |= c
            mask[v] |= c
            total += color(rest-{(u,v)})
            mask[u] ^= c
            mask[v] ^= c
        return total
    return color(set(edges))


if __name__ == "__main__":
    for b,L,B,D in TABLE:
        assert evaluate(b,L,tableau_entry) == (B,D)
        assert evaluate(b,L,character_entry) == (B,D)
        if b <= 3:
            assert isolated(b,L) == B
        print("checked", b,L,B,D,flush=True)
    assert graph_check([(i,j) for i in range(3) for j in range(3,6)]) == 12
    for t in range(2,7):
        assert graph_check(prism(t)) == 4**t+8
    residues = {(5+6*u*v+30*e)%60 for u in (68,162)
                for v in (1,2,4) for e in (0,1)}
    assert residues == {i for i in range(60) if i%6 == 5 and i%5 != 0}
    print("checked K3,3, prisms t=2..6 and all residues")
