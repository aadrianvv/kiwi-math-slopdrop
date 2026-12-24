"""Exact ray certificates for symmetric flatness in dimensions at most five.

Python 3.9+, standard library only. Run without -O.
M contains lower triangles in Vallentin, thesis section 4.5.2, pp. 63-64.
For cutting a polytope, coordinates Y/d represent y=2Qx.
"""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt

M=[
[[2],[0,2],[1,-1,2],[-1,0,-1,2],[-1,0,-1,0,2]],
[[3],[1,2],[1,0,2],[-2,-1,-1,3],[-2,-1,-1,1,3]],
[[3],[1,3],[1,1,3],[-1,-1,-1,3],[-2,-2,-2,0,5]],
[[3],[1,3],[-1,-1,3],[-1,-1,1,3],[-1,-1,-1,-1,3]],
[[5],[1,3],[-2,-1,5],[-2,-1,2,5],[-1,-1,-2,-2,5]],
[[5],[1,5],[-1,-1,5],[-1,-1,1,5],[-2,-2,-2,-2,6]],
[[4],[2,6],[-1,-2,4],[-1,-2,1,4],[-2,-2,-1,-1,6]]]

CERT = [
    "-0-++ -0000 0-000 0-+00 000-+",
    "--0++ -0-0+ -00+0 0-000 00-+0 0000-",
    "---++ -0000 -000+ 0-000 0-00+ 00-00 00-0+ 000-0 000-+",
    "--00+ --++0 -0000 -000+ -00+0 -0+00 0-000 0-00+ 0-0+0 0-+00 00--+ 00-00 00-0+ 000-0 000-+",
    "--++0 -0000 -000+ -00+0 -0+00 0-000 0-00+ 00--+ 00-00 00-0+ 000-0 000-+",
    "--00+ -0000 -000+ -00+0 -0+00 0-000 0-00+ 0-0+0 0-+00 00--+ 00-00 00-0+ 000-0 000-+",
    "--00+ --++0 -0000 -000+ 0-000 0-00+ 0-0+0 0-+00 00-00 00-0+ 000-0 000-+ 0000-",
]
D = range(5)


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def quad(A, x):
    return dot(x, [dot(row,x) for row in A])


def inverse(A):
    B = [[Fraction(x) for x in A[i]] + [Fraction(i==j) for j in D] for i in D]
    for j in D:
        assert B[j][j] > 0
        B[j] = [x / B[j][j] for x in B[j]]
        for k in D:
            if k != j:
                B[k] = [x - B[k][j]*y for x,y in zip(B[k],B[j])]
    return [row[5:] for row in B]


def ray_mass(Q, j):
    V = [tuple({"+":1, "-":-1, "0":0}[x] for x in word)
         for word in CERT[j].split()]
    assert all(len(v)==5 and any(v) for v in V)
    den = 2 if j==3 else 1
    assert all(sum(v[a]*v[b] for v in V)==den*Q[a][b] for a in D for b in D)
    return Fraction(len(V),den)


def box(Q):
    # The entries of the dictionary are vertex -> bit mask of tight constraints.
    return {tuple(s[i]*Q[i][i] for i in D)+(1,):
            sum(1 << (2*i+int(s[i]>0)) for i in D)
            for s in product((-1,1), repeat=5)}


def cut(V, v, b, bit):
    # Retain v.y <= b. A vertex P=(Y,d) has signed slack b*d-v.Y.
    inside, outside, out = [], [], {}
    for P,mask in V.items():
        slack = b*P[-1] - dot(v,P[:-1])
        if slack > 0:
            out[P] = mask
            inside.append((P, mask, slack))
        elif slack < 0:
            outside.append((P, mask, -slack))
        else:
            out[P] = mask | bit
    if not outside:
        return out
    # A crossing edge contributes one new vertex. The intersection of all
    # old constraints tight at both ends must contain just these two vertices.
    masks = list(V.values())
    for P,m,a in inside:
        for R,n,c in outside:
            joint = m & n
            if bin(joint).count("1") < 4:
                continue
            if any(k != m and k != n and (k & joint) == joint for k in masks):
                continue
            W = tuple(c*x+a*y for x,y in zip(P,R))
            h = gcd(*W)
            W = tuple(x//h for x in W)
            assert W[-1] > 0 and W not in out
            out[W] = joint | bit
    assert out and len(set(out.values()))==len(out)
    return out


def insert_row(basis, x, cols, p=1009):
    # Row-echelon insertion mod a prime, eliminating on `cols` columns.
    x = [a % p for a in x]
    for i in range(cols):
        if not x[i]:
            continue
        if i not in basis:
            u = pow(x[i], -1, p)
            basis[i] = [(a*u)%p for a in x]
            return None
        x = [(a-x[i]*b)%p for a,b in zip(x,basis[i])]
    return x[cols:]


def rigidity(V,Q,A,bound):
    # A missing active or violated normal has Q[v] <= bound by Cauchy.
    assert all(bound * A[i][i] < 16 for i in D)
    tests = [(quad(Q,v),v) for v in product(range(-3,4),repeat=5) if any(v)]
    tests = [(b,v) for b,v in tests if b <= bound]
    constraints = {}
    for P in V:
        tight = []
        for b,v in tests:
            s = b*P[-1] - dot(v,P[:-1])
            assert s >= 0
            if s==0:
                tight.append(v)
        pivots = {}
        tail = []
        for v in tight:
            rest = insert_row(pivots, list(v)+[v[a]*v[b] for a in D for b in range(a+1)],5)
            if rest is not None:
                tail.append(rest)
        assert len(pivots)==5
        for row in tail:
            insert_row(constraints,row,15)
    assert len(constraints)==14


def check(j):
    L = M[j]
    Q = [[L[max(a,b)][min(a,b)] for b in D] for a in D]
    A = inverse(Q)
    mass = ray_mass(Q,j)
    V = box(Q)
    # Only an OUTER approximation of the Voronoi cell is needed.
    cuts = [(quad(Q,v), v) for v in product(range(-2,3),repeat=5) if any(v)]
    for i,(b,v) in enumerate(sorted(cuts)):
        if b > (2,4,5,4,9,10,10)[j]:
            break
        V = cut(V,v,b,1 << (10+i))
    bound = max(quad(A,P[:-1]) / (P[-1]**2) for P in V)
    assert bound == (5,6,Fraction(26,3),7,11,13,12)[j]
    assert bound <= mass
    rigidity(V,Q,A,bound)
    assert len(V)==(42,96,180,192,282,342,366)[j]
    print(f"R{j+1}: {len(V)} vertices, 4 mu^2 <= {bound} <= {mass}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert all(1009 % d for d in range(2, isqrt(1009)+1))
    assert len(M)==len(CERT)==7
    for j in range(len(M)):
        check(j)
