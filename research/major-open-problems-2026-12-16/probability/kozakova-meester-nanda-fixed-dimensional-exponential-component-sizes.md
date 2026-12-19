# Fixed-dimensional Poisson nearest-neighbour component sizes have exponential scale

**Theorem.** For every fixed \(d\ge2\), let \(N_d\) be the number of vertices in the weak component of the Palm point at zero in the unit-intensity Poisson nearest-neighbour graph, with one outgoing arrow per point. There are constants \(0<c_d<C_d<\infty\) such that, for every \(n\ge2\),
\[
                       e^{-C_dn}\ \le\ \mathbb P(N_d=n)
                                  \ \le\ C_d e^{-c_dn}.                 \tag{1}
\]
In particular the total-size tail has exponential, not \(n\log n\), logarithmic scale. No limiting exponential rate or sharp constant is asserted. The upper bound follows from the [tagged-skeleton exponential moments](kozakova-meester-nanda-tagged-skeleton-uniform-moments.md); the proof below gives the point-mass lower bound by a planar construction with an incoming-edge shield.

[Kozáková–Meester–Nanda (2006), printed pp.529–530](https://arxiv.org/pdf/math/0605640#page=3) state the \(n\log n\) scale in Theorem 1.2 for the maximum **path length through the root**, then explicitly note the difficulty of more precise fixed-dimensional statements about the **number of points**. Their high-dimensional generation law is separate. This manuscript treats the fixed-dimensional size statistic. It is related to the deterministic size/depth constructions of [Eppstein–Paterson–Yao 1997, §§3–5](https://link.springer.com/content/pdf/10.1007/PL00009293.pdf), but uses an induced grid tree with bounded mean log subtree size and shields the Poisson component against all exterior incoming arrows. Focused primary-source and internal checks found no earlier exact fixed-dimensional size scale. In dimension one the weak component itself is a path on consecutive points, so the \(n\log n\) scale there is already in the 2006 path theorem.

## 1. An induced lattice tree with small mean log subtree size

Construct rooted trees \(G_k\) in the nearest-neighbour **lattice** graph of \(\mathbb Z^2\), induced on their vertex sets. Their bounding squares are \([-L_k,L_k]\times[0,2L_k]\) with unique bottom vertex \((0,0)\), the root. Start with \(L_0=1\) and a single point. Given \(l=L_{k-1}\), set
\[
 L_k=3l+3,\qquad A=2l+2,\qquad B=2l+1,\qquad T=4l+5 .
\]
Place two upper copies of \(G_{k-1}\) with roots \((\pm A,T)\), and two vertically reflected copies with roots \((\pm A,B)\) and their remaining vertices below \(B\). Add the vertical stem on \(x=0\) from \(0\) to \(L_k\), the horizontal trunk on \(y=L_k\) from \(-A\) to \(A\), and the side trunks on \(x=\pm A\) from \(B\) to \(T\). All endpoints and intervening lattice sites are included.

The four boxes are separated: their horizontal sides lie in \([\pm A-l,\pm A+l]\) and their vertical ranges are either \([1,2l+1]\) or \([4l+5,6l+5]\). The central stem misses the boxes by at least \(l+2\) in the horizontal direction, and the horizontal trunk misses them by at least \(l+2\) vertically. Each side trunk meets its two assigned boxes only at the given ports. A site one step outside such a box can be lattice-adjacent inside along that face only in the same column, which is the port column; different corners of the junctions are diagonal rather than adjacent. Thus the only lattice edges are those of the four trees and their intended attachments to the connector tree. The new bottom root is unique, establishing the induction. In particular any nonedge of this planar configuration has Euclidean distance at least \(\sqrt2\).

Let \(n_k=|G_k|\). Counting the connector minus the four already-counted ports gives \(n_k=4n_{k-1}+11l+12\), hence \(n_k=\Theta(4^k)\) since \(L_k=O(3^k)\). Orient the rooted tree toward the bottom root and write \(s_v\) for the descendant subtree size of \(v\), including \(v\). A vertex first introduced as a connector at scale \(j\) has all its descendants in its copy of \(G_j\): the unique entry of that copy is its root port. There are at most \(4^{k-j}O(3^j)\) such vertices, and each has \(\log s_v=O(j+1)\); the one-point initial copies also obey the bound. Therefore
\[
                \sum_{v\in G_k}\log s_v
                    \le C\sum_{j=0}^k 4^{k-j}3^j(j+1)=O(n_k).           \tag{2}
\]
For a given \(n\), choose the least \(k\) with \(n_k\ge n-1\), and take an ancestor-closed prefix of \(n-1\) vertices in this rooted tree. It remains induced and its subtree sizes can only decrease. Since \(n_k=O(n)\) by the bounded successive size ratio, (2) holds with \(O(n)\) for this pruned tree. Append the mate \((0,-1)\) of the root. The root was the sole vertex at height zero; the mate has no other lattice adjacency. Embed the configuration in the first two coordinates of \(\mathbb R^d\).

## 2. Open placement regions preserve all tree arrows

Let \(\epsilon=1/100\). Keep the root and its mate at their given nominal positions. For each nonroot vertex \(v\) of the pruned tree, moving outward from the root, change the unit displacement from its parent to the displacement in the same direction of length \(1+\epsilon/s_v^2\). This defines deterministic target sites \(X'\). Along any ancestry the integer sizes \(s_v\) strictly decrease, so each perturbed site moves by at most \(\epsilon\sum_{j\ge1}j^{-2}<2\epsilon\) from its lattice position. In particular all nominal nonedges have length at least \(\sqrt2-4\epsilon\). At \(v\), the edge to a child of subtree size \(s'<s_v\) is longer than the edge to the parent by at least \(\epsilon/s_v^3\), since \((s_v-1)^{-2}-s_v^{-2}\ge s_v^{-3}\) for \(s_v\ge2\). The root–mate distance is 1, strictly less than any other incident tree edge.

About each perturbed nonroot target site in \(X'\) use a placement ball of radius \(\epsilon/(100s_{\operatorname{parent}(v)}^3)\); about the mate use \(\epsilon/(100(n-1)^3)\). The root is fixed by the Palm convention. When all desired points lie in their placement balls, each comparison of a vertex's two incident lengths changes by at most the sum of the two opposite tolerances and twice its own tolerance. For a parent-versus-child comparison at \(v\), each tolerance is at most \(\epsilon/(100s_v^3)\), so the strict order is preserved. The core comparison is preserved since the first outgoing-from-root length increment was at least \(\epsilon/(n-1)^2\). The nonedge gap remains greater than any intended edge length, because both endpoint tolerances are at most \(\epsilon/100\). Thus among the placed tree points all arrows go to the desired parent, and the two core vertices choose one another. All intended outgoing edge lengths are less than 1.02.

The placement balls are disjoint. Their volume product costs only \(e^{-O_d(n)}\): the log cost is a constant per point plus a constant times \(\sum_v\log s_{\operatorname{parent}(v)}+\log(n-1)\), bounded by \(O(n)\) by (2) and the uniform lattice degree. This step is why a long increasing chain alone would not give the exponential lower bound.

## 3. Shield the exact component size

The placement event by itself would allow unprescribed incoming arrows. The following finite shield prevents all of them at the same exponential cost. Write \(\delta=\epsilon/100\), \(a=3/2\), \(\eta=1/100\), and set
\[
 K=\bigcup_{x'\in X'}\{z:\ |z-x'|=a,\ \operatorname{dist}(z,X')\ge a-2\delta\}.
\]
Take a maximal \(\eta\)-separated subset \(Q\) of this compact union of sphere pieces. It is an \(\eta\)-net of \(K\). Assign each net point to a sphere on which it lies; elementary ball packing inside each sphere's \(\eta/2\) neighborhood gives \(|Q|\le C_d n\). At each \(q\in Q\) use two further placement balls of radius \(\eta/100\), centered at \(q\pm(\eta/10)e_1\) for any fixed unit vector \(e_1\). These specify one guard pair. All guard placement balls are mutually disjoint and disjoint from the tree placement balls. Different guard pairs are separated by at least \(0.78\eta\), the distance within each pair is at most \(0.22\eta\), and all guard points stay much farther than 1.02 from the actual tree sites.

Let \(U\) be the union of radius-three balls about the deterministic tree sites. Require one Poisson point in each nonroot tree and guard placement ball, and no other Poisson points in \(U\). Every placement ball is contained in \(U\). Every guard point is farther than \(3-a-0.11\eta\) from any point outside \(U\), by the ball of the center associated to its sphere, so the guards choose their own mates. Tree arrows are unchanged by guard or outside points.

For any point \(y\notin U\), choose an actual tree site \(x\) minimizing its distance. Then \(|y-x|\ge3-\delta>a\). The point \(z\) at distance \(a\) along the segment from \(x\) to \(y\) lies in the Voronoi cell of \(x\) **among tree sites only** (that cell is a convex intersection of half-spaces). Consequently its distance from every actual tree site is at least \(a\). Translate \(z\) by \(x'-x\), where \(x'\) is the corresponding deterministic target: the translated point lies in \(K\), since both it and every tree site moved by at most \(\delta\). Pick a net point within \(\eta\), and an actual guard point \(g\) from its pair. Then
\[
                        |g-z|\le\delta+\eta+0.11\eta<a,
                        \qquad |y-g|<|y-x|.
\]
It follows that no outside point can have a tree site as nearest neighbour. The guards themselves choose one another, so the tree component has **exactly** \(n\) vertices.

The event probability is \(e^{-|U|}\) times the product of all placement-ball volumes. Here \(|U|\le n\kappa_d 3^d\), the guard balls have fixed volumes and there are at most \(2C_d n\) of them, and the tree placement product was bounded in §2. Hence the probability is at least \(e^{-C_dn}\) for every \(n\ge2\). This proves the claimed matching exponential scale.