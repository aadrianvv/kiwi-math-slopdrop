# Finite-ball restriction can destroy nonnegative Ollivier curvature

Proof and [exact integer transport certificates](doubling-convex-censor-replay.py). This rules out a localization method, not volume doubling.

**Theorem.** A connected simple graph with nonnegative Ollivier curvature for the half-lazy simple random walk can have a geodesically convex radius-one ball whose curvature becomes negative under either (i) censoring, which changes steps leaving the ball into holding steps, retaining the original degree measure, or (ii) taking the half-lazy simple random walk of the induced subgraph. There is also one infinite example of maximum degree 12 for which both failures occur on balls of every integer radius about one centre; convex bounded domains of arbitrarily large diameter in this example give the same obstruction.

The spectral and killed Green localization criteria for the Hutchcroft–Münch direction concern Dirichlet spectra and killed Green functions of the **original** kernel. Neither criterion authorizes re-using the ambient curvature estimate as a curvature assertion on the finite restricted kernel. Compare [Guo–Huang–Huang, Proposition 4.8](https://arxiv.org/html/2611.02010v1) (Bakry–Émery/log-Harnack) and [Zhou, arXiv:2607.27162](https://arxiv.org/abs/2607.27162) for the corresponding Ollivier log-Harnack input. No impossibility is claimed for arbitrary finite reweightings or analytically using the ambient walk. For example, on a gated set, the nearest-point gate is nonexpanding and necessarily sends a neighbour outside the set to the unique boundary vertex it is adjacent to. In that case the censored law is a pushforward of the ambient law and preserves nonnegative curvature on retained edges.

## 1. Graphs and a common dual certificate

Put o=0, x=1, y=2, A={3,4,5,6} and B={7,8,9,10}. Let H_s have, and only have, all edges of three cliques: {o,x}∪A, {o,y}∪B, and {x,y}∪C with C={11,…,10+s}. Denote the two restrictions of interest by Q_cen and Q_ind.

The finite example is H_1 and D=B(o,1)={o,x,y}∪A∪B. D is geodesically convex: the only outside vertex is adjacent to x and y, and any path leaving D is shortened by using the xy edge (or deleting a retracing). In particular all distances used for Q_cen and Q_ind are intrinsic to D without changing the displayed dual test.

The infinite example is G=H_3 □ Z, the ordinary Cartesian product. Its maximum degree is 12. All vertical edges have curvature zero: unit translation in the integer direction carries one law to the other, while moving all vertices distance one (and height is harmonic). Its horizontal edges are treated in §3. Given R≥1 let D_R=B_G((o,0),R). At layer j=R−1, the vertices o,x,y,A,B are in D_R, and C is outside. At both x,y the outward vertical neighbour is also outside; if R≥2 their inward vertical neighbours are in D_R (if R=1 neither vertical neighbour is in). The same horizontal test works in any bounded domain ({o,x,y}∪A∪B)×[-R,R], which is convex in the geodesic sense by convexity of both factors. In any use below x,y and A,B without vertical labels refer to the chosen layer.

Write d for the common degree of x,y in whichever original or induced kernel is being considered, so each non-holding neighbour in the kernel has mass 1/(2d). Under censoring d is the original degree. Let b be the number of neighbours originally present but censored at each endpoint (b=0 for induced). Let q be the number of retained vertical neighbours at each endpoint (q=0 in the finite graph), so d=6+b+q. On the combined supports of the two restricted laws define f=-1 on A, +1 on y, B and any retained vertical neighbours of y, and 0 on o,x and any retained vertical neighbours of x. The only possible distance obstruction is a pair with opposite values ±1. Such a pair is distinct and never adjacent, even in the full graph, so this is a 1-Lipschitz test for either metric. The difference of the expectations is
$$
Q_{\star}f(y)-Q_{\star}f(x)=\frac12+\frac{b+4+q+3}{2d}
=1+\frac{1}{2d},\quad \star\in\{\mathrm{cen},\mathrm{ind}\}.
$$
Therefore curvature is negative. In H_1 the two d's are 7 and 6, respectively. In G they are 11 and 7 for balls with R≥2, or 11 and 6 when R=1. The certificate is merely a lower bound, which suffices. In the finite and infinite censored examples it is attained by matching A to B in arbitrary order at distance two, retained vertical neighbours across x/y at distance one, and the surplus x mass to y.

## 2. Exact finite certificates

Vertex degrees in H_1 are o:10, x,y:7, A,B:5, z=11:2. In the following tables all masses are integer numerators for the indicated denominator. First match the full common mass at each identical support point. The table then lists every remaining move with its multiplicity (omitted multiplicity one). Costs are full integer distance costs, diagonals zero. The edge representatives exhaust the graph by permutations inside cliques and simultaneous swapping (x,A)↔(y,B).

| Edge | Denominator | Residual moves | Cost |
|---|---:|---|---:|
| 0→1 | 140 | 0→1:60; 7→1:3; 7→3; 8→3:2; 8→4:3; 8→5:2; 9→5; 9→6:3; 7→2:3; 9→11:3; 10→11:7 | 113 |
| 0→3 | 20 | 0→3:8; 7→3; 2→1; 8→4; 9→5; 10→6 | 17 |
| 1→3 | 70 | 1→3:28; 2→3:2; 2→0:2; 2→4; 11→4; 11→5:2; 11→6:2 | 46 |
| 1→11 | 28 | 1→11:5; 3→11:2; 4→11:2; 5→11:2; 6→11; 0→2:2; 6→2; 1→2:2 | 25 |

The A–A and B–B edges admit a coupling by transposing their endpoints, fixing all other vertices and moving each point distance at most one. For x–y with denominator 14, after diagonals send 6 from x to y and four units along a bijection A→B; the latter have distance two via o. Total cost 14.

## 3. Exact infinite certificates

The horizontal kernel at (v,0) holds mass 1/2, gives mass 1/(2d_v) to each horizontal and vertical neighbour, and is translated at all other layers. Full degrees are o:12, x,y:11, A,B:7, C:6. Unadorned labels refer to layer zero; a superscript + or − refers to integer coordinate ±1. A bilateral move such as o^±→1^±:11 means one move of mass 11 for each sign, with the same sign on the source and target. The usual product distance d_H+|coordinate difference| is used. Again match all common mass on the diagonal first.

| Edge | Denominator | Residual moves | Cost |
|---|---:|---|---:|
| 0→1 | 264 | 0→1:120; 7→1; 7→3; 7→4; 7→5; 7→6; 7→2; 7→11:5; 8→11:7; 8→12:4; 9→12:8; 9→13:3; 10→13:9; 10→1^±:1 each; 0^±→1^±:11 | 231 |
| 0→3 | 168 | 0→3:72; 2→3:2; 7→3:3; 2→1:5; 7→4:4; 8→4; 8→5:5; 8→6; 9→6:4; 0^±→3^±:7; 10→3^+:5; 9→3^−:3; 10→3^−:2 | 161 |
| 1→3 | 154 | 1→3:66; 2→3:3; 11→3; 2→0:4; 11→4:4; 11→5:2; 12→5:2; 12→6:4; 1^±→3^±:7; 13→3^+:4; 12→3^−; 13→3^−:3 | 140 |
| 1→11 | 132 | 1→11:49; 3→11:6; 4→11:5; 0→2:5; 6→12:2; 4→12; 5→12:2; 1→13:3; 5→13:2; 1^+→11^+:6; 5→11^+; 0→11^+; 1→11^+:3; 6→11^−:4; 5→11^−; 1^−→11^−:6 | 132 |

Within A, B and C, the global same-layer endpoint transposition, repeated identically in all layers, is an automorphism that displaces each point by at most one. For x–y with denominator 22 the residual flow is 10 on x→y, four A→B moves at distance two, and two vertical same-sign x^±→y^± moves, total 20. Reflection and translation in the integer coordinate and the finite symmetries exhaust all other edges. Thus all original edges have nonnegative curvature, which by the triangle inequality is equivalent to global Lipschitz contraction of the half-lazy law.


## 4. Harmonic traces can fail even on gated grid rectangles

A different finite localization is the **trace**: start at a point of D, take the next step, and if it leaves D wait for the next return. This retains the reversible measure restricted to D on a finite graph. For a test f on D, its trace expectation at x is Q Hf(x), where Hf is the extension harmonic on the complement, with boundary values f. A counterexample persists for this rule at the original metric, even on a gated set in a triangle-free graph.

Take the Cartesian grid G={0,…,5}×{0,…,6} with the ordinary half-lazy simple random walk. The rectangle D={0,1,2}×{0,…,5} is gated and geodesically convex, with its ordinary Manhattan metric. (The gate clamps both coordinates; its distance to any point of D is additive through that gate.) The ambient walk has nonnegative curvature on all edges. For edges in the interior, or parallel to one fixed side with neither endpoint a corner, translate the local law along the edge; all mass moves exactly one. A corner-to-side edge has endpoint degrees 2 and 3. Match identical sites, send 1/4 of the corner mass to the side endpoint, and send 1/6 of the perpendicular corner neighbour to its counterpart one step farther along the side direction. The two remaining masses of 1/12 go to the second point along the side at distances 2 and 3, total cost 5/6. A side-to-interior edge perpendicular to the side has degrees 3 and 4. After diagonals send 1/3 of the side endpoint mass to the interior endpoint, and 1/8 from each of the two lateral neighbours to its counterpart one step inward. Send the remaining three masses of 1/24 to the point two steps inward at respective distances 2, 3 and 3. Total cost 11/12. These cases exhaust the grid edges.

Use f(i,j)=i+j on D and x=(1,0), y=(2,0). All neighbours of x are retained, so its trace expectation is 7/6. The expectation at y is \(1+(1+3+Hf(3,0))/6\). The exact exterior harmonic value is \(Hf(3,0)=1509199/500772>3\), giving
\[
  Q_{\rm tr}f(y)-Q_{\rm tr}f(x)=3011515/3004632>1.
\]
Thus the trace has negative curvature in the metric of the original induced rectangle. Giving every new long trace transition its own unit edge would change the metric and is not the localization being tested.

Exact replay (standard-library Python only, no optimization or numerical tolerance):
~~~python
from fractions import Fraction as F

V = [(i,j) for i in range(6) for j in range(7)]
D = {(i,j) for i in range(3) for j in range(6)}
U = [x for x in V if x not in D]
index = {v:i for i,v in enumerate(U)}
m = len(U)
A = [[F(0) for _ in range(m+1)] for _ in range(m)]
for i,(x,y) in enumerate(U):
    N = [(a,b) for a,b in [(x-1,y),(x+1,y),(x,y-1),(x,y+1)]
         if 0 <= a < 6 and 0 <= b < 7]
    A[i][i] = F(len(N))
    for w in N:
        if w in D:
            A[i][-1] += sum(w)
        else:
            A[i][index[w]] -= 1
for i in range(m):
    p = A[i][i]
    assert p
    A[i] = [a/p for a in A[i]]
    for j in range(m):
        if j != i:
            q = A[j][i]
            A[j] = [a-q*b for a,b in zip(A[j], A[i])]
h = A[index[(3,0)]][-1]
assert h == F(1509199,500772)
assert (h+3)/6 == F(3011515,3004632) > 1
~~~

There is a useful exact positive boundary for this rule. If every connected component of G\D has a clique as its vertex boundary in D, then the trace of any nonnegatively curved finite graph preserves nonnegative curvature in the induced D metric. Indeed D is isometric: replace every excursion between two boundary vertices of such a component by their edge (or erase it if they are the same). For a 1-Lipschitz \(f\) on D, all the harmonic extension values in an exterior component lie between the extrema of f on its boundary clique. This range has width at most one, so the extension is globally 1-Lipschitz. Applying the ambient contraction to \(QHf=Q_{\rm tr}f\) on edges in D proves the assertion. This condition permits the outside clique in H_s from §1, even though its boundary is not gated and censoring there fails. The grid counterexample has an exterior component adjoining many nonadjacent boundary points.
