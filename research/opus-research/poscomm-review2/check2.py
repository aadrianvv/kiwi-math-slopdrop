# Independent exact toy checks for the second review of Theorem 1. Exact integers/Fractions, except
# the parameter section (mpmath logs). Written without using the author's scripts.
import random, itertools
from fractions import Fraction as Fr
import networkx as nx, mpmath as mp
random.seed(20241)
def rnd(d=7): return Fr(random.randint(0, d), random.randint(1, d))
def mul(A, B):
    Bt = list(zip(*B)); return [[sum(a*b for a, b in zip(r, c) if a and b) for c in Bt] for r in A]

# ---------- 1. entry identity for AB-BA (dense random rational matrices)
for n in (2, 3, 5, 8):
    for _ in range(60):
        A = [[rnd() for _ in range(n)] for _ in range(n)]; B = [[rnd() for _ in range(n)] for _ in range(n)]
        AB, BA = mul(A, B), mul(B, A)
        for x, y in itertools.permutations(range(n), 2):
            o1 = sum(A[x][z]*B[z][y] for z in range(n) if z not in (x, y))
            o2 = sum(B[x][z]*A[z][y] for z in range(n) if z not in (x, y))
            assert AB[x][y]-BA[x][y] == B[x][y]*(A[x][x]-A[y][y]) + A[x][y]*(B[y][y]-B[x][x]) + o1 - o2
print("1. entry identity: exact equality on 240 random pairs")

# ---------- 2. (U), (1.1): girth > 2R, orientation along a proper R-colouring
def orient(G, col): return [(u, v) if col[u] < col[v] else (v, u) for u, v in G.edges()]
def powers(q, edges, R):
    C = [[0]*q for _ in range(q)]
    for x, y in edges: C[x][y] = 1
    P = [[[int(i == j) for j in range(q)] for i in range(q)]]
    for _ in range(R): P.append(mul(P[-1], C))
    return P
def girth_graph(n, g, tries):                    # random graph with no cycle of length < g
    G = nx.empty_graph(n)
    for _ in range(tries):
        u, v = random.sample(range(n), 2)
        if G.has_edge(u, v): continue
        try: d = nx.shortest_path_length(G, u, v)
        except nx.NetworkXNoPath: d = 10**9
        if d + 1 >= g: G.add_edge(u, v)
    return G
def structure(q, edges, R):
    P = powers(q, edges, R)
    assert not any(map(any, P[R]))
    tot = [[sum(P[k][x][y] for k in range(R)) for y in range(q)] for x in range(q)]
    U = max(map(max, tot)) <= 1
    D = [{y for y in range(q) if tot[x][y]} for x in range(q)]
    ok11 = all(y not in D[z] for x, y in edges for z in D[x] if z not in (x, y))
    return P, D, U, ok11
cnt = 0
for R in (3, 4, 5):
    for _ in range(25):
        q = random.randint(20, 45); G = girth_graph(q, 2*R+1, 1500)
        col = {}                                   # random proper colouring with R colours (greedy, retry)
        for _t in range(500):
            col = {}
            for v in random.sample(range(q), q):
                free = [c for c in range(R) if all(col.get(w) != c for w in G[v])]
                if not free: break
                col[v] = random.choice(free)
            if len(col) == q: break
        if len(col) < q: continue
        _, _, U, o = structure(q, orient(G, col), R); assert U and o; cnt += 1
print("2. (U),(1.1): ok on", cnt, "random graphs with girth > 2R")
_, _, U, o = structure(4, [(0, 1), (1, 3), (0, 2), (2, 3)], 3); assert not U
_, _, U, o = structure(3, [(0, 1), (1, 2), (0, 2)], 3); assert not U and not o
print("   negative controls (4-cycle, triangle): (U) fails / (1.1) fails, as expected")

# ---------- 3. norm on the blown-up 7-cycle, and Lemma 2 steps 3-5 in exact arithmetic
q, R = 7, 3; G = nx.cycle_graph(7); col = [0, 1, 0, 1, 0, 1, 2]; E0 = orient(G, col)
P, D0, U, o = structure(q, E0, R); assert U and o
for trial in range(12):
    s, m = random.choice([(3, 4), (4, 3), (5, 2)]); N = s*m*q
    idx = lambda j, i, v: (j*m+i)*q+v
    F = [[idx(j, random.randrange(m), random.randrange(q)) for j in range(s)] for _ in range(6)]
    Fp = F + [[x] for x in range(N)]
    def g(S, k):
        out = [0]*N
        for x in S:
            b, v = x//q*q, x % q
            for y in range(q): out[b+y] += P[k][v][y]
        return out
    gens = [g(S, k) for S in Fp for k in range(R)]
    norm = lambda u: max(sum(a*abs(b) for a, b in zip(h, u)) for h in gens)
    C0 = lambda u: [sum(P[1][x % q][y]*u[x//q*q+y] for y in range(q)) for x in range(N)]
    unit = lambda y: [int(x == y) for x in range(N)]
    assert all(norm(unit(y)) == 1 for y in range(N))
    for j in range(s): assert norm([int(x//(m*q) == j) for x in range(N)]) <= q
    for _ in range(10):
        u = [rnd()*random.choice((-1, 1)) for _ in range(N)]; v = [a*Fr(random.randint(-5, 5), 5) for a in u]
        w = [rnd()*random.choice((-1, 1)) for _ in range(N)]
        assert norm(v) <= norm(u) and norm([a+b for a, b in zip(u, w)]) <= norm(u)+norm(w)
        assert norm(C0(u)) <= norm(u) and max(map(abs, u)) <= norm(u)
    # random sparse nonnegative A, B; choose per copy an edge and a type as in Step 2
    A = [[rnd(3) if random.random() < .15 else Fr(0) for _ in range(N)] for _ in range(N)]
    B = [[rnd(3) if random.random() < .15 else Fr(0) for _ in range(N)] for _ in range(N)]
    D = lambda x: {x//q*q+z for z in D0[x % q]}
    for typ in (1, 2):
        sig = {}
        for j in range(s):
            for i in range(m):
                x, y = random.choice(E0); z = x
                if typ == 2:
                    c = [z for z in D0[x] if z not in (x, y)]
                    if not c: continue
                    z = random.choice(c)
                sig[idx(j, i, z)] = idx(j, i, y)
        def psi(om):
            y = sig[om]
            return unit(y) if typ == 2 else [0 if z in D(om) else B[z][y] for z in range(N)]
        def pair(h, u): return sum(a*b for a, b in zip(h, u) if a and b)
        for S in F:
            W = [om for om in S if om in sig]
            u = [sum(t) for t in zip(*[psi(om) for om in W])] if W else [0]*N
            T = A if typ == 1 else B
            lhs = sum(pair(T[x], u) for x in S)
            low = sum(sum(A[om][z]*B[z][sig[om]] for z in range(N) if z not in D(om)) for om in W) if typ == 1 \
                  else sum(B[om][sig[om]] for om in W)
            assert lhs >= low                                             # Step 3
            for k in range(R):                                            # Step 5: diagonal terms vanish
                for om in W: assert pair(g([om], k), psi(om)) == 0
                if typ == 2: assert pair(g(S, k), u) == 0
                tot = pair(g(S, k), u); best = 0                          # decoupling: some I gives >= total/4
                for r in range(1 << s):
                    I = [S[a] for a in range(s) if r >> a & 1]; gi = g(I, k)
                    best = max(best, sum(pair(gi, psi(om)) for om in W if om not in I))
                assert 4*best >= tot
        # Step 4: exact expectation and range, S' = transversals, their subsets, single points
        for S1 in F[:2]+[F[0][:2], [F[1][0]]]:
            hs = [g(S1, k) for k in range(R)]
            Bh = [[sum(h[z]*B[z][y] for z in range(N) if h[z]) for y in range(N)] for h in hs]
            M = max(max(map(max, Bh)), max(Fr(sum(r[j*m*q:(j+1)*m*q]), q) for r in Bh for j in range(s)))  # least M: S' good
            for h in hs:
                for j in range(s):
                    X = [pair(h, psi(om)) if om in sig else 0 for om in range(j*m*q, (j+1)*m*q)]
                    cap, mean = (M, M/m) if typ == 1 else (1, Fr(1, m))
                    assert max(X) <= cap and Fr(sum(X))/(m*q) <= mean
print("3. norm axioms, Lemma 1, Steps 3,4,5 of Lemma 2: exact on 12 toy lattices, both types")

# ---------- 4. compactness is needed in Lemma 4: S = forward shift, A = sum S^k C S*^(k+1), B = S
n = 14; w = [Fr(1, 2**(i+1)) for i in range(n)]
C = [[w[i] if j == i+1 else Fr(0) for j in range(n)] for i in range(n)]
A = [[Fr(0)]*n for _ in range(n)]
for i in range(n):
    for j in range(n):                                                    # (S^k C S*^(k+1))(i,j) = C(i-k, j-k-1)
        A[i][j] = sum((C[i-k][j-k-1] for k in range(n) if i-k >= 0 and j-k-1 >= 0), Fr(0))
S = [[Fr(int(i == j+1)) for j in range(n)] for i in range(n)]
L, Q = mul(A, S), mul(S, A)
assert all(L[i][j]-Q[i][j] == C[i][j] for i in range(n-1) for j in range(n-1))
assert all(A[i][j] == 0 for i in range(n) for j in range(n) if j != i+2)
print("4. positive non-compact pair with [A,B] = weighted shift, B NOT upper triangular; A(i,i+2) = partial sums:",
      [str(A[i][i+2]) for i in range(4)])

# ---------- 5. Prop 3 against the known upper bound: C0=[diag(R-colour), C0/(colour difference)]
B1 = [[Fr(P[1][x][y], (col[y]-col[x]) or 1) for y in range(q)] for x in range(q)]
A1 = [[Fr((R-1-col[x])*(x == y)) for y in range(q)] for x in range(q)]
X, Y = mul(A1, B1), mul(B1, A1)
assert all(X[i][j]-Y[i][j] == P[1][i][j] for i in range(q) for j in range(q))
print("5. C0 = [diagonal, positive nilpotent] with cost <= R-1; Prop. 3 gives lower bound of order sqrt(R): compatible")

# ---------- 6. parameters: explicit log10(m) for which all inequalities of Step 6 hold
mp.mp.dps = 60
assert mp.e*128/3 < 116
for M in (1, 2, 10):
    R = (8*M*M+1)**2+1
    for q in (mp.mpf(10)**4, mp.mpf(10)**50):
        s = mp.ceil(700*M*M*q*q); a = 464*M*M*q*q
        assert s/(32*q) > 21 and 3*s/(128*q*M*M) >= 16 and 3*s/(128*M*M*q*q) >= 16
        lm = s                                       # try ln m = s
        l3 = mp.log(R)+s*mp.log(2)+4*(mp.log(a)-lm)
        l2 = mp.log(s*q*R)+lm+16*(mp.log(a/4)-lm)
        p1 = mp.exp(-21)+mp.exp(l2)+mp.exp(l3); lnN = mp.log(s*q)+lm
        Lp2 = 3*lnN+mp.log(R)+16*(mp.log(a/4)-lm)
        # 2N^2 ln(16M^2N+1)+ln 3 < 2.3 N^3 :
        fin = mp.log(2)+mp.log(lnN+mp.log(17*M*M)+2)-mp.log(mp.mpf('2.3'))-lnN
        assert lm > mp.log(a) and p1 < mp.exp(-9) and Lp2 < -9 and fin < 0
        print("6. M=%d R=%d q=%s: ln m = s = %s works" % (M, R, mp.nstr(q, 3), mp.nstr(s, 5)))
print("check2: OK")
