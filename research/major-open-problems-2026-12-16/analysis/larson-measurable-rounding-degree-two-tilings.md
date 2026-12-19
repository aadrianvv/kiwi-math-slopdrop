# Measurable wavelet sets inside doubly two-fold tiling supports

Let \(A\) be an expansive integer \(d\times d\) matrix, \(d\ge1\). Suppose a measurable \(f:\mathbb R^d\to[0,\infty)\) satisfies
\[
 \sum_{k\in\mathbb Z^d} f(x+k)=1,\qquad
 \sum_{j\in\mathbb Z} f(A^j x)=1
 \quad\text{for a.e. }x,
 \tag{1}
\]
and its pointwise positive support \(E=\{f>0\}\) has at most two points in almost every translation orbit and in almost every dilation orbit. Then there exists a **measurable** \(W\subset E\) whose indicator satisfies both identities (1). The argument also works for an invertible integer \(A\) with \(|\det A|>1\) if an ambient simultaneous fundamental set for \(A,\mathbb Z^d\) is already known to exist.

This is the bounded-support-multiplicity case of the nonnegative form of [Bownik–Rzeszotnik–Speegle, *Are MSF wavelets minimally supported?*, Problem 2.3](https://arxiv.org/pdf/2507.09818#page=4), not a full answer to Larson's orthonormal wavelet problem. For actual dyadic orthonormal wavelets with both support multiplicities at most two, [Rzeszotnik–Speegle (2002)](https://doi.org/10.1090/S0002-9939-02-06416-X) already proved the conclusion using the wavelet cancellation identities, which force elementary four-cycles (see the account in [BRS, §2](https://arxiv.org/pdf/2507.09818#page=7)). No cancellation identity is required here: the proof handles even cycles without a bound on their lengths, as well as bi-infinite paths. BRS Theorem 3.3 gives nonmeasurable rounding for general nonnegative tiling functions via infinite doubly stochastic matrices. We address measurability in the stated degree-two scope.

## 1. Support edges project to a torus ancestry tree

Write \(Q=[0,1)^d\), \(\Delta=|\det A|>1\), and \(\tau(x)=x\bmod\mathbb Z^d\) in \(Q\). Choose a measurable simultaneous fundamental tile \(W_0\) for translations and dilations; for expansive \(A\) this is the [Dai–Larson–Speegle theorem](https://par.nsf.gov/servlets/purl/10095657#page=9) (Theorem 3.2 in the cited survey). On a conull set the inverse \(w:Q\to W_0\) of \(\tau|_{W_0}\) is a measurable piecewise integer translation. It identifies dilation representatives with a second copy of \(Q\), with measure class Lebesgue. Construct the support bipartite graph on these two copies: \(\xi=A^j w(v)\in E\) is one edge from its dilation vertex \(v\) to its translation vertex \(u=\tau(\xi)\), carrying weight \(f(\xi)\). The translation and dilation vertex sums are each one, by (1).

The ambient graph on \(Q\) has parent map \(S(u)=Au\bmod\mathbb Z^d\), a \(\Delta\)-to-one map whose inverse branches each shrink Lebesgue measure by \(\Delta^{-1}\). Discard all eventually periodic points. They form a null set: for each \(j>0\), \(S^j u=u\) imposes \((A^j-I)u\in\mathbb Z^d\); expansivity makes this a finite set on the torus. Even under the stated more general hypothesis, \(A^j-I\) has positive rank because some eigenvalue of \(A\) has modulus greater than one, and its solution set is null. The images and inverse images of null sets under \(S\) are null. In the remaining ambient graph every component is a tree (an undirected cycle with one parent per vertex would have to be a directed cycle), with a distinguished end approached by following parents. All its vertices have coalescing parent paths. The downward cone of \(a\in Q\) consists of all \(z\) with \(S^h z=a\) for some \(h\ge0\). Relative height, increasing by one at every parent step, is intrinsic up to an additive constant in each tree; it is Borel on pairs in one tree, via \(S^h x=S^k y\).

A support edge at level \(j\ge0\) projects to the ambient path from \(v\) to \(S^j v\). At level \(j=-m<0\), its translation vertex \(u=\tau(A^{-m}w(v))\) satisfies \(S^m u=v\), so its projection is a path down the tree; its vertex at downward distance \(h\le m\) from \(v\) is \(\tau(A^{-h}w(v))\). This handles all signs and all translation offsets. A level-zero edge projects to one ambient vertex. There are no parallel support edges on the retained set: two levels for the same pair \(u,v\) would give \(S^a x=S^b x\) for unequal nonnegative \(a,b\) and an endpoint \(x\), hence eventual periodicity. Begin by restricting all constraints to a conull Borel set saturated under \(S\) and every inverse branch. To do so, use Borel representatives for the measurable data, discard the exceptional orbits for (1), the support-degree conditions and the tile \(W_0\), discard coordinates of the exceptional frequency sets where representatives changed, then take the ambient saturation of all these null projection sets. The projections are countable unions of nonsingular affine images, and the final saturation remains null. All support-graph constructions below are on this invariant conull set.

## 2. Finite ambient crossings at each positive weight scale

An edge of weight one is an isolated graph component, since its endpoints both have vertex sum one. Every other component is two-regular, and its positive edge weights alternate \(t,1-t\) for some \(0<t<1\). Thus each such component is contained, for some integer \(n\ge2\), in the measurable support layer
\[
 E_n=\{\xi\in E:1/n\le f(\xi)\le1-1/n\}.
\]
It has finite Lebesgue measure since \(\int_{\mathbb R^d}f=1\) by translation tiling. For each integer \(j\) let \(V_{n,j}\subset Q\) be the dilation coordinates of the edges in this layer at level \(j\). Their frequency locations are \(A^j w(V_{n,j})\); these are pairwise disjoint modulo null sets for distinct \(j\), with masses \(\Delta^j |V_{n,j}|\).

The expected number (integrating over a normalized ambient vertex \(a\) with Lebesgue measure on \(Q\)) of upward projected edge paths in the layer passing through \(a\) is at most
\[
 \sum_{j\ge0}\sum_{h=0}^j\Delta^h |V_{n,j}|
 \le \frac{\Delta}{\Delta-1}|E_n|.
 \tag{2}
\]
Here each \(S^h\) multiplies measure with multiplicity by \(\Delta^h\). For downward edges the corresponding sum is bounded by
\[
 \sum_{m\ge1}\sum_{h=0}^m\Delta^{-h}|V_{n,-m}|
 \le \frac{\Delta}{\Delta-1}\sum_{m\ge1}|V_{n,-m}|
 \le \frac{2\Delta}{\Delta-1}.
 \tag{3}
\]
At a fixed \(h\), the map \(v\mapsto\tau(A^{-h}w(v))\) is a measurable selection of an inverse branch of \(S^h\), so its image has measure \(\Delta^{-h}\) times the original measure (partition into the finitely many inverse branches). The last inequality uses the degree bound on the dilation side. After discarding the null exceptional ambient sets for (2)–(3) in countably many layers, and saturating them, every ambient vertex has only finitely many projected paths crossing it from each layer.

## 3. Orient the lines measurably

Every graph line lies in one layer \(E_n\). Its two graph rays have well-defined ambient ends: after deleting any finite ambient ball, only finitely many of the ray's projected edge paths meet the ball, by §2, so the remaining ray stays in a single component of its complement. The consistent components of these complements specify an end. These ends may be equal.

Lines whose two rays both approach the distinguished parent end have no positive-measure vertices. Indeed, fix any ambient cone \(C_a\) below \(a\) and a layer \(n\). Each such line meeting \(C_a\) leaves it in both directions. It has only finitely many vertices projected into the cone, and uses a projected edge path crossing the boundary of the cone, hence visiting \(a\). By finite crossings there are only finitely many of these lines meeting \(C_a\), so altogether only finitely many vertices of such lines in this cone and layer. Let \(B_n\subset Q\) be the ambient coordinates of vertices on these lines. Then
\[
   \Delta^{-h}\#\{v\in B_n:S^h v=a\}\longrightarrow0
\]
for almost every \(a\), since the entire cone of \(a\) meets \(B_n\) in a finite set. Yet the integral of each displayed normalized count is \(|B_n|\), by the constant-Jacobian inverse-branch formula, and the counts are bounded by one. Dominated convergence gives \(|B_n|=0\). Discard the ambient saturation of the union over \(n\). This argument does **not** assume height grows along a ray tending to the parent end, which need not hold when the ray makes deep finite detours.

On each remaining bi-infinite line, if exactly one ray approaches the parent end, orient toward that ray. Otherwise both rays go to downward ambient ends. Along a ray to any such end the ambient height tends to \(-\infty\), because the ray eventually stays in each successively deeper descendant cone of that end. There is a finite nonempty set of line vertices of maximal height, defined intrinsically by relative-height comparison. Choose its lexicographically least vertex (using the side label to break coincident-coordinate ties) as anchor, and orient the line toward the lexicographically smaller of the two neighboring vertices at this anchor. On every finite even cycle choose the lexicographically least vertex and then its smaller neighbor to orient the cycle. These choices are measurable: all support neighbors are generated by countably many explicit translations and dilation powers on Borel domains; finite-degree walks in either direction can be enumerated measurably. A ray approaches the parent end exactly when, for each ancestor cone based along the initial ambient vertex's parent path, it is eventually outside that cone. This is a countable test on its ordered vertices, since each ray already has an ambient end. Relative heights and finite anchor choices use only countable comparisons inside each enumerated component. This also establishes the measurability of the sets \(B_n\) above.

On every oriented cycle and line, select the outgoing edges of the translation vertices. Each dilation vertex then receives exactly one selected edge, and every translation vertex has exactly one selected edge. Select all isolated weight-one edges as well. The frequencies of the selected edges form a measurable subset \(W\subset E\), each frequency being tested at its canonical two normalized coordinates. This is a perfect matching of the conull orbit representatives and proves both tilings in (1).
