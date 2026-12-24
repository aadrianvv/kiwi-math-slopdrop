# Fixed-size random convex holes: the leading constant exists in all dimensions

**Scope and priority.** [Balko–Scheucher–Valtr, *Tight bounds on the expected number of holes in random point sets*, open-problems paragraph after Theorem 7](https://arxiv.org/pdf/2111.12533#page=6) explicitly ask whether \(n^{-d}\mathbb E H_{d,k}^K(n)\) has a limit for every \(d\) and \(k\ge d+1\). Their order \(\Theta(n^d)\) is prior. They already had limit existence for all \(k\) in \(d=2\) by their Theorem 7 and for \(k=d+1\) by Reitzner–Temesvari, Theorem 1.4. The argument here covers the remaining \(d\ge3,\ k\ge d+2\) as well, gives an integral for the constant, and yields an \(L^2\) and volume-mark law. This is separate from the largest-hole theorem with a growing number of vertices. The formula is not a closed-form evaluation of the separately asked numerical planar constants.

Fix a convex body \(K\subset\mathbb R^d\), \(d\ge2\), of volume \(V>0\), and an integer \(k\ge d+1\). Take \(n\) independent uniform points in \(K\). A \(k\)-hole is the hull \(P\) of an unordered set of \(k\) sample points, each a vertex of \(P\), with no sample point in its interior. Almost surely all such hulls are full-dimensional, and there are no unselected points on their boundaries. Put \(m=k-d\).

**Theorem.** There is an explicit constant \(0<C_{d,k}(K)<\infty\), given by (3) below, such that for every bounded measurable real \(f\),
\[
 n^{-d}\sum_{P\ {\rm a}\ k{\rm -hole}} f(n|P|/V)
 \ \xrightarrow{L^2}\ C_{d,k}(K)\int_0^\infty f(t)\frac{t^{m-1}e^{-t}}{\Gamma(m)}\,dt.          \tag{1}
\]
In particular the literal expectation limit exists, and the scaled volume of a hole drawn uniformly from the realized holes has conditional distribution tending, in probability, to the gamma law of shape \(k-d\) and rate one. Equivalently, the empirical scaled volumes satisfy the displayed limit upon division by the hole count.

## 1. Flattening along a maximal anchor frame

For a fixed \(k\)-tuple, choose a \(d\)-point subset whose \((d-1)\)-simplex volume is largest. It is almost surely unique: equality for distinct subsets is a nonidentity polynomial equation in the sampled coordinates after squaring volumes, as a vertex present in only one subset can change that squared volume. Denote the selected locations by \(a=(a_1,\ldots,a_d)\), their span by \(H=H(a)\), and their \((d-1)\)-simplex volume by \(A>0\). Choose its unit normal \(\nu\) measurably (e.g. oriented by the ordered anchors). Write every remaining location as \(x_i+z_i\nu/n\) with \(x_i\in H\), \(z_i\in\mathbb R\). For fixed anchors the change of variables has Jacobian \(n^{-m}\). Define
\[
 Q=Q(a,x,z)=\operatorname{conv}\bigl(a_1,\ldots,a_d,\ x_1+z_1\nu,\ldots,x_m+z_m\nu\bigr),
 \qquad t=|Q|/V .
\]
The unrescaled hull \(Q_n\) satisfies \(n|Q_n|/V=t\) exactly, and convex position of the \(k\) sites is invariant under this invertible affine flattening.

For almost every \(a\in K^d\), \(H\) crosses the interior of \(K\), and the points \(x\in H\) for which \(\mathbf 1_K(x+z\nu/n)\) does not tend to \(\mathbf 1_{K\cap H}(x)\) are contained in the relative boundary of \(K\cap H\), of \((d-1)\)-measure zero. Indeed the relative interior of that section lies in the ambient interior when \(H\) crosses it. The largest-frame indicator for the unrescaled \(k\) points tends almost everywhere to the indicator that \(a\) is the largest simplex among the projected points \(a,x_1,\ldots,x_m\) in \(H\). Each competing simplex volume converges by continuity; the equality cases in the projected variables have measure zero, since any competing set replaces a nonempty collection of anchors, and its projected determinant can be made zero by collapsing its new vertices to a retained anchor, or all to a common point if it retains none. The anchor determinant stays nonzero. Finally the void factor given the selected points is \((1-t/n)^{n-k}\to e^{-t}\) on the admissible sample domains.

The needed integrable bound handles arbitrarily degenerate anchor frames. If \(a\) is largest, each barycentric coefficient of \(x_i\) in that simplex has magnitude at most one. Replacing the corresponding anchor by \(x_i\) multiplies the projected volume by the magnitude of that coefficient, and projecting the actual competitor cannot increase its volume. Consequently every \(x_i\) lies in a fixed region in \(H\) of measure at most \(C_d A\). Conversely, \(Q\) contains the pyramid with base the anchor simplex and apex \(x_i+z_i\nu\), so
\[
 t\ \ge\ A\max_i|z_i|/(dV).                                                    \tag{2}
\]
For \(n\ge2k\), the integrand of the first moment (apart from \(n^{-m}\)) is bounded by \(\|f\|_\infty e^{-t/2}\) with \(x_i\) restricted to this bounded barycentric region. For each fixed \(a\) this is integrable; the \(x\)-volume bound is \(O_{d,k}(A^m)\) and the height integral from (2) is \(O_{d,k,V}(A^{-m})\). Their product is uniform even as \(A\to0\). This proves domination first for each anchor and then over \(K^d\).

Let \(\mathcal E(a,x,z)\) be the condition that \(Q\) has all \(k\) prescribed vertices and that \(a\) is largest among their projected \(d\)-point subsets in \(H\). For \(f=1\), symmetry among the \(\binom{k}{d}\) choices of the anchor set and \(\binom nk n^{-m}/n^d\to1/k!\) give the constant
\[
 C_{d,k}(K)=\frac{1}{d!\,m!\,V^k}
  \int_{K^d} \int_{(K\cap H)^m}\int_{\mathbb R^m}
  \mathbf 1_{\mathcal E(a,x,z)}e^{-|Q|/V}\,dz\,d_Hx\,da.                        \tag{3}
\]
Here \(d_Hx\) is the product of \((d-1)\)-dimensional Euclidean measures. Finiteness follows from (2). For positivity, choose distinct \(x_i\) in the strict interior of the anchor simplex. Its projected maximality is strict, since every competing simplex contained in it misses an anchor vertex. Assign \(z_i=g(x_i)\), where \(g(x)=|x|^2-\ell(x)\) on \(H\) for the affine interpolation \(\ell(a_j)=|a_j|^2\), so the anchor heights are zero. Every lifted point is strictly exposed by a tangent plane from below, by strict convexity of \(g\); all nonanchor heights are negative, ensuring full dimension. These conditions persist in an open neighborhood of the chosen \(x,z\), giving positive integral.

With a bounded measurable \(f\), the same first moment gives (3) with the added factor \(f(t)\) in the integrand. For fixed \(a,x\), the allowed heights form a measurable cone under positive scaling: convex position is invariant under multiplying heights by a common positive number, and the projected condition does not use them. Also \(t\) is homogeneous of degree one in heights. Thus on that cone the sublevel \(\{t\le r\}\) has \(m\)-dimensional measure \(r^m\) times the unit sublevel's measure (finite by (2)). Weighting by \(e^{-t}\) gives the gamma mark in (1), with the same constant (3). No regularity of \(f\) is needed, since \(t\) is exactly the scaled volume for every \(n\).

## 2. Disjoint ordered pairs factor in the second moment

For two disjoint \(k\)-tuples, make the preceding change of variables separately, with spans \(H,H'\), associated lifted volumes \(Vt,Vt'\), and a factor \(n^{-2m}\). For almost every pair of anchor tuples, their normals are not parallel: conditional on the first frame, parallelism would require all the independent second anchors to have equal projection onto its normal. Almost surely no anchor of either lies in the other span, by a nonzero determinant polynomial, and almost every other projected point in \(H\) lies outside \(H'\) and conversely. For fixed scaled coordinates, each unrescaled hull lies in a slab of width \(O(1/n)\) around its own span. Therefore eventually no chosen vertex from one tuple lies in the other hull. Moreover the intersecting part of the two slabs inside the bounded set \(K\) has volume \(O_{H,H',z,z',K}(n^{-2})\): use independent coordinates along the two normals in their linear span and integrate over the bounded orthogonal fibers. The normalized union volume times \(n\) consequently tends to \(t+t'\). The simultaneous void factor for the other \(n-2k\) sites tends to \(e^{-t-t'}\).

For dominance the union volume is at least half the sum of the hull volumes; for \(n\ge4k\) this bounds the joint integrand by \(\|f\|_\infty^2 e^{-(t+t')/4}\) on the same pair of bounded barycentric regions. The two independent integrations in (2) give the same uniform domination after conditioning on both frames. The whole limit factors into the two copies of the first-moment integral. The disjoint ordered pair count is \(\binom nk\binom{n-k}{k}\), and both choices of maximal-frame labels supply \(\binom{k}{d}^2\); normalized by \(n^{2d}\) and including the Jacobian, the coefficient tends to \(1/(d!m!)^2\).

## 3. Shared vertices contribute only \(O(n^{2d-1})\)

There is a useful variant of the anchor argument: if a vertex \(y\) has to be in the anchor frame, the largest \(d\)-point simplex containing \(y\) has volume at least \(1/d\) times the unconstrained maximum. To see this, project \(y\) onto the span of an unconstrained maximal simplex; some barycentric coefficient has magnitude at least \(1/d\) because they sum to one. Replace that anchor by \(y\); the projected simplex already has that volume ratio, and the actual simplex is at least as large. If \(y\) was already an anchor, the claim is immediate. Consequently for a constrained maximal frame all projected barycentric coefficients are bounded by \(d\), instead of one, and (2) and the uniform prism-volume bounds hold with enlarged dimensional constants.

Fix an overlap size \(1\le j\le k\) for two ordered \(k\)-tuples, and select their labels. Choose a maximal anchor frame in the first, and a maximal frame in the second constrained to contain one specified shared label. Sum over the finitely many anchor patterns. Let \(r\ge1\) be the number of shared labels among the second anchors. The second tuple has \(k-j\) fresh labels, of which \(d-r\) are anchors, so \(m'=k-j-d+r\) are fresh nonanchors. Drop constraints that prescribed points of one tuple lie outside the other hull. The probability of avoidance by all unselected points is at most \(\exp[-c n(v_1+v_2)]\) for large \(n\), where \(v_i\) are the two hull volumes divided by \(V\); this again uses union volume at least half the sum.

Conditionally on the entire first tuple and on the fresh second anchors, the event \(v_2\le u\) restricts each fresh second nonanchor to the prism over the bounded barycentric region, with perpendicular distances at most \(d V u/A_2\) by the pyramid lower bound, where \(A_2\) is the second anchor area. Its volume is \(O_d(Vu)\) independently of the anchor. Ignoring all restrictions on already fixed sites, the cumulative probability for the \(m'\) fresh sites is at most \(C u^{m'}\). Integrating against the factor \(\exp(-cn v_2)\) gives \(O(n^{-m'})\), uniformly in the conditional positions; this is also true if \(m'=0\). The identical prism argument for the first tuple's \(m=k-d\) nonanchors gives \(O(n^{-m})\) for the remaining \(\exp(-cn v_1)\) factor. There are \(O(n^{2k-j})\) choices of the labels and only fixed-size finite patterns. Thus the total shared contribution is bounded by
\[
 O(n^{2k-j-m-m'})=O(n^{2d-r})=O(n^{2d-1}),
\]
also with either bounded test-function weight. This argument uses no small-angle estimates for shared frames; their near-degeneracy is absorbed by the volume of each prism.

Together the disjoint and overlapping second moments establish (1). For \(f=1\) the limiting count is positive, so dividing (1) by the count also proves convergence in probability of the empirical scale-\(n\) normalized volume distribution. In particular its distribution functions tend to the continuous gamma distribution at every argument, including in the sense of the conditional law of a uniformly chosen hole.
