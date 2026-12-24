# Cubic logarithmic growth of Vershik's fundamental-polytope types

For an \(n\)-point metric \(d\), its fundamental or Kantorovich–Rubinstein–Wasserstein polytope is
\[
 P(d)=\operatorname{conv}\{p_{ij}:i\ne j\},\qquad
 p_{ij}=(e_i-e_j)/d_{ij}\quad\text{in }\{\textstyle\sum x_i=0\}.
\]
Write \(U_n\) for the number of abstract face-poset isomorphism classes over all \(n\)-point metrics, and \(U_n^{\rm gen}\) for the number over strict metrics with simplicial \(P(d)\). Then
\[
                     \log U_n^{\rm gen}=\Theta(n^3),
          \qquad     \log U_n=\Theta(n^3).                       \tag{1}
\]
The same holds with the ordered-pair vertex labels retained. The lower bound already occurs among distances arbitrarily close to a constant metric, and hence among Euclidean metrics in \(\mathbb R^{n-1}\). No limiting leading constant is asserted.

**Original scope and prior.** [Vershik, Arnold Mathematical Journal (2015), Problem 1(2)](https://amj.math.stonybrook.edu/html-articles/Files-2015-2024/14-05/) requests asymptotic estimates of the number of face-poset types, particularly the open (generic) ones. [Gordon–Petrov (2017), Theorem 2](https://armj.math.stonybrook.edu/html-articles/Files-2015-2024/17-63/index.html) gives \(\Omega(n^2)\) and \(O(n^3\log n)\) for the logarithms of the naturally labelled counts, as well as the generic face numbers and the admissibility criterion used below. [Delucchi–Kühne–Mühlherr, arXiv:2408.15584v4, §§3–4](https://arxiv.org/html/2408.15584v4) describes the type fan by a secondary fan, distinguishes the finer Wasserstein arrangement starting at six points, and enumerates small cases. The new argument counts the lattice faces of the secondary polytope and builds a family with exponentially many visible thresholds in each of quadratically many independent variables. In particular it yields the sharp logarithmic order even for abstract face lattices. The separate Euclidean universality clause Problem 1(4) (negative in general, positive for strict types) is treated in [Ferudun, October 2026](https://eulersolve.org/papers/amr-040-0001/); that is not a new claim here.

## 1. Upper bound for all metrics, including ties

Let \(A=\{0\}\cup\{r_{ij}=e_i-e_j:i\ne j\}\). Lift \(0\) by height zero and \(r_{ij}\) by height \(d_{ij}\), and use the marked lower subdivision, retaining all active input points in each cell. The cells containing \(0\) as an active point and having full dimension correspond exactly to the facets of \(P(d)\), as in the secondary-fan correspondence of Delucchi–Kühne–Mühlherr. Explicitly, a supporting form \(\lambda x=1\) of a facet of \(P(d)\) gives the lower support plane of height \(\lambda x\), with active labels \(0\) and all \(r_{ij}\) for which \(\lambda r_{ij}=d_{ij}\). They span because the points \(p_{ij}\) in that facet affinely span a hyperplane not through zero. Conversely a full-dimensional lower cell with \(0\) active has height intercept zero, so its support gives a facet of \(P(d)\) with precisely those active \(p_{ij}\). This recovers all facet/input-point incidences, even when some \(p_{ij}\) are redundant rather than vertices. To recover vertices, take the intersection of the label sets of the facets containing a point (the intersection of an empty family means all labels). The resulting set consists of labels in the point's minimal face; it is a singleton exactly for a vertex, since all vertices occur among the distinct \(p_{ij}\). Facet/vertex incidences determine the face lattice. Thus the number of possible labelled types is bounded by the number of marked regular subdivisions of \(A\).

By the [GKZ secondary polytope theorem](https://page.mi.fu-berlin.de/rote/Papers/pdf/Recursively-regular%2Bsubdivisions%2Band%2Bapplications.pdf#page=4) (GKZ, *Discriminants, Resultants, and Multidimensional Determinants*, Ch. 7, Theorem 2.4), the nonempty faces of the secondary polytope of \(A\) are in bijection with its marked regular subdivisions. Its vertices are the GKZ vectors of the regular triangulations: each coordinate sums the normalized volumes of full-dimensional simplices containing the corresponding point as a vertex. Use the rank \(n-1\) lattice \(\{x\in\mathbb Z^n:\sum x_i=0\}\) in the ambient hyperplane. Dropping the last coordinate identifies it with \(\mathbb Z^{n-1}\); normalized volume is \((n-1)!\) times coordinate volume, so every lattice simplex has integral normalized volume. Every \(r_{ij}\) projects into the radius-two \(\ell^1\) ball, of coordinate volume \(4^{n-1}/(n-1)!\). Hence each coordinate of every GKZ vertex is an integer between \(0\) and \(V=4^{n-1}\), since the simplex interiors are disjoint.

For a face of dimension \(j-1\), choose \(j\) affinely independent vertices and take their barycenter. Its open simplex is full-dimensional relative to that face, so the barycenter lies in the relative interior of the face. Distinct faces have disjoint relative interiors; recording the denominator \(j\) and integer numerator (the sum of the vertices) therefore bounds the total number of faces by
\[
         \sum_{j=1}^{M+1}(jV+1)^M
         \ \le\ (M+1)((M+1)V+1)^M
         \ =\ \exp(O(n^3)),
         \qquad M=|A|=n(n-1)+1 .
\]
This avoids assuming that any non-generic type is determined by a single generic refinement.

## 2. Lower bound via a cheap cycle and binary thresholds

We use the following consequence of the [Gordon–Petrov admissible-graph criterion, Theorem 3](https://armj.math.stonybrook.edu/html-articles/Files-2015-2024/17-63/index.html). For disjoint sets of sources and targets of the same size, the oriented edges of a perfect matching have their \(p_{ij}\) in a common proper face of \(P(d)\) exactly when that matching minimizes total distance among the bipartite perfect matchings. Indeed their criterion is precisely that no cyclic reassignment reduces cost, equivalent to no permutation reducing cost by decomposition into cycles. Equivalently, apply Kantorovich duality to the equal unit masses on the two sets and use the fact that an optimal transport can be chosen to be a permutation; equality in the dual gives a common supporting form on the matching.

Let \(k=\lfloor n/9\rfloor\), introduce \(k\) auxiliary sources \(x_\ell\) and \(2k\) auxiliary targets \(y_\ell^0,y_\ell^1\), \(1\le\ell\le k\), and split all remaining points into two terminal groups \(L,R\) of almost equal sizes. Fix \(0<\delta<1/4\). All distances are assigned symmetrically on unordered pairs, with zero diagonal. For each \(a\in L,b\in R\), the distance \(d_{ab}\) is a separate free variable in \((1-\delta,1+\delta)\). The other specified distances are
\[
\begin{aligned}
 d(x_\ell,y_\ell^\epsilon)&=1+\delta\,2^{-\ell}\epsilon
                &&(1\le\ell\le k,\ \epsilon=0,1),\\
 d(a,y_1^\epsilon)&=d(x_k,b)=1 &&(a\in L,b\in R,\ \epsilon=0,1),\\
 d(x_\ell,y_{\ell+1}^\epsilon)&=1 &&(1\le\ell<k,\ \epsilon=0,1).
\end{aligned}
\]
Every pair not yet specified has distance \(1+2\delta\). The metric is strict, since \(1+2\delta<2(1-\delta)\).

Fix \(a,b\) and a binary vector \(\epsilon=(\epsilon_1,\ldots,\epsilon_k)\). The selected bipartite problem has source set \(\{a,x_1,\ldots,x_k\}\) and target set \(\{b,y_1^{\epsilon_1},\ldots,y_k^{\epsilon_k}\}\). The edges other than the expensive \(1+2\delta\) ones are exactly a single alternating cycle. Its only two perfect matchings are:
- the diagonal one with \(ab\) and all \(x_\ell y_\ell^{\epsilon_\ell}\);
- the shifted one with \(a y_1^{\epsilon_1}\), \(x_\ell y_{\ell+1}^{\epsilon_{\ell+1}}\) for \(\ell<k\), and \(x_k b\).

Any matching using an expensive edge costs more than \(k+1\), because the only possibility of a negative deviation from one is the single edge \(ab\), with deficit less than \(\delta\). The shifted matching costs \(k+1\); the diagonal one beats it precisely when
\[
                            d_{ab}<1-\delta\sum_{\ell=1}^k2^{-\ell}\epsilon_\ell.
                                                                    \tag{2}
\]
Thus the labelled face incidence sees each of \(2^k\) distinct thresholds of \(d_{ab}\), using no other terminal-pair variable. Independently pick any of the \(2^k+1\) complementary intervals for every \(ab\). Different choices give different labelled types by (2).

For each of these finitely many choices the witness inequalities are strict, so a sufficiently small simultaneous generic perturbation of *all* pair distances preserves them and strict triangles. Choose it off every balanced alternating cycle hyperplane. The resulting fundamental polytope is simplicial: at any proper exposed face all tight arrows form a bipartite digraph with disjoint tail and head sets (otherwise a strict triangle would be saturated). An undirected cycle would force one of the excluded alternating equalities by summing the equalities for the exposing linear form. A forest's vectors \(r_{ij}\) are linearly independent by leaf elimination, and remain so under scaling. Hence every facet is a simplex. Also all \(p_{ij}\) are vertices under strict triangles, as in the admissible-graph criterion; for an elementary direct witness, remove that direct edge from the complete weighted graph, use the distance potential from \(j\) in the remaining graph, and scale it down so its difference between \(i,j\) is exactly \(d_{ij}\). The remaining shortest-path distance is strictly greater than \(d_{ij}\), so every other constraint is strict.

The construction produces at least \((2^k+1)^{|L||R|}=\exp(\Omega(n^3))\) labelled generic types. Forgetting all labels loses at most \((n(n-1))!\) possibilities per abstract combinatorial type, since the entire lattice is determined by its vertices and their incidences. This is \(\exp(O(n^2\log n))\), proving (1). The distances can all be as close to one as desired for each \(n\), by reducing \(\delta\) and taking the perturbation small. Such a neighborhood is Euclidean: anchoring the last point at zero, the Gram matrix with entries \((d_{in}^2+d_{jn}^2-d_{ij}^2)/2\) for \(i,j<n\) is positive definite at the regular simplex and remains so nearby.

## 3. The finer Wasserstein arrangement really has a logarithmic gap

For comparison, the number \(W_n\) of full-dimensional chambers of the Wasserstein arrangement intersecting the strict metric cone satisfies
\[
                              \log W_n=\Theta(n^3\log n).
\]
Its hyperplanes compare two alternating matchings along a simple even cycle, as in [Delucchi–Kühne–Mühlherr, Definitions 3.1, 3.7 and Proposition 3.8](https://arxiv.org/html/2408.15584v4). There are at most \(n^{O(n)}\) such cycles, and the arrangement has ambient dimension \(\binom n2\), giving the upper bound by the usual hyperplane region count.

For the lower bound, take \(k=\lfloor n/4\rfloor\), a fixed set of \(k\) auxiliary pairs \((x_i,y_i)\) on distinct points, and split the remaining \(n-2k\) points into almost equal \(L,R\). Vary the \(|L||R|\) terminal distances \(d_{ab}\) independently in \((1-\delta,1+\delta)\). Fix all other distances in generic position inside a sufficiently small interval \((1-\delta/(4k+4),1+\delta/(4k+4))\). For each pair \(a,b\) and permutation \(\pi\) of the \(k\) pairs, consider the cycle whose alternating matchings are the diagonal matching \(ab\) plus the auxiliary pairs, and the path matching with edges \(a y_{\pi(1)},x_{\pi(1)}y_{\pi(2)},\ldots,x_{\pi(k-1)}y_{\pi(k)},x_{\pi(k)}b\). Its hyperplane is a single threshold for \(d_{ab}\), in the interior of its variable interval, with no other variable distance. The \(k!\) different permutations give distinct affine threshold functions of the fixed distances: their positive edge sets together with the fixed diagonal pairs reconstruct the path from \(a\), and no positive edge is a diagonal pair. The generic choice of fixed distances makes all these thresholds distinct for every \(a,b\), and avoids all arrangement hyperplanes independent of the varying distances. Now choose any of the \(k!+1\) resulting intervals for each \(ab\), then choose a point of their product avoiding the remaining hyperplanes. All are strict metrics, and the chosen interval data give different arrangement signs. We obtain at least \((k!+1)^{|L||R|}\) chambers, as claimed. These comparison hyperplanes need not be realized as switches of *optimal* matchings, which is why this factorial gain does not apply to the type count in (1).
