"""Numerical sanity checks for PROOF.md (floating point; the proof does not depend on them).
Usage: python3 check.py      (numpy, scipy, networkx)"""
import numpy as np, networkx as nx
from math import sqrt
from scipy.optimize import linprog

def data(G):
    G = nx.convert_node_labels_to_integers(G)
    n = len(G); A = nx.to_numpy_array(G); deg = A.sum(1)
    Q = A/deg[:, None]
    d = np.array(nx.floyd_warshall_numpy(G))
    return G, n, A, deg, Q, d

def W1(mu, nu, d):
    I = np.nonzero(mu > 0)[0]; K = np.nonzero(nu > 0)[0]
    c = d[np.ix_(I, K)].ravel(); Aeq = []; b = []
    for a in range(len(I)):
        r = np.zeros((len(I), len(K))); r[a] = 1; Aeq.append(r.ravel()); b.append(mu[I[a]])
    for a in range(len(K)):
        r = np.zeros((len(I), len(K))); r[:, a] = 1; Aeq.append(r.ravel()); b.append(nu[K[a]])
    return linprog(c, A_eq=np.array(Aeq), b_eq=b, method='highs').fun

seven = nx.Graph([(0,1),(0,2),(0,3),(0,5),(1,5),(1,6),(2,4),(3,4)])
eleven = nx.Graph([(0,1),(0,9),(1,3),(9,3),(1,2),(9,2),(3,4),(3,10),(3,5),(5,4),(5,10),(5,6),(5,8),(6,7),(6,8),(2,4),(2,10),(10,8),(7,8)])
grid = nx.grid_2d_graph(9, 6)
tri = nx.Graph()
for i in range(9):
    for j in range(9):
        for a, b in ((1,0),(0,1),(1,1)):
            tri.add_edge((i,j), ((i+a)%9,(j+b)%9))
circ = nx.circulant_graph(60, [1,2])
star = nx.cartesian_product(nx.petersen_graph(), nx.cycle_graph(3))
strip = nx.power(nx.path_graph(40), 2)
tests = dict(seven=seven, eleven=eleven, path40=nx.path_graph(40), cycle61=nx.cycle_graph(61), grid=grid,
             triangular_torus=tri, circulant=circ, petersen_x_C3=star, path_squared=strip)
for name, G0 in tests.items():
    G, n, A, deg, Q, d = data(G0); D = max(2, int(deg.max()))
    P = (np.eye(n)+Q)/2; J = (np.eye(n)+P)/2
    k = max(W1(P[x], P[y], d) for x, y in G.edges)
    assert k <= 1+1e-7, (name, 'curvature', k)
    pi = deg/deg.sum(); E = np.array(G.edges); N = 400
    Jt = np.eye(n); prev1 = prev2 = 0.; worst = [0]*4
    for t in range(N+1):
        a = (Jt*d).sum(1); m1 = pi@a; m2 = pi@(Jt*d**2).sum(1)
        if t >= 1:
            worst[0] = max(worst[0], m1/(0.25+6*sqrt(D*t)))
            worst[1] = max(worst[1], m2/t)
        p = Jt/deg[None, :]
        tv = np.abs(Jt[E[:,0]]-Jt[E[:,1]]).sum(1)          # l1 distance across edges
        if t >= 1: worst[2] = max(worst[2], tv.max()/(24*sqrt(D/t)))
        # exchange identity and the increment bound
        grad = np.abs(p[:, E[:,0]]-p[:, E[:,1]]).sum(1)
        lhs = (deg@grad); assert abs(lhs-tv.sum()) < 1e-8
        J1 = Jt@J; inc = (J1*d).sum(1)-a
        assert (inc <= grad/4+1e-10).all()
        if t >= 1:                                          # doubling bound, Lemma 5
            for R in range(1, 12):
                if t >= 12*R:
                    good = a <= R/4
                    ratio = ((d <= 2*R)@deg)/((d <= R)@deg)
                    if good.any():
                        worst[3] = max(worst[3], (ratio[good]/(4*np.exp(min(700,576*D*R*R/t)))).max())
        Jt = J1
    print(f"{name:17s} n={n:3d} D={D} max W1={k:.4f}  ratios to proved bounds: mean {worst[0]:.3f}, "
          f"l1 {worst[2]:.3f}, doubling {worst[3]:.3f};  sup_t E d^2/t = {worst[1]:.3f}")
# Lemma 2 on long circulant strips: the normalized sums should stay bounded in t
G, n, A, deg, Q, d = data(nx.circulant_graph(500, [1, 2]))
J = 0.75*np.eye(n)+0.25*Q
a = np.zeros(n); b = np.zeros(n); a[0] = 1; b[1] = 1; best = [0, 0, 0]
for t in range(1, 1025):
    a = a@J; b = b@J; m = a@d[0]; w = abs(a-b)
    for q in (1, 2, 3):
        best[q-1] = max(best[q-1], (w*abs(d[0]-m)**q).sum()/t**((q-1)/2))
print("Lemma 2, strip, sup over t<=1024 for q=1,2,3:", [round(float(v), 3) for v in best])
print("all assertions passed")
