# Sublinear variance for Aldous–Krikun's fixed-cardinality Poisson paths in dimensions at least three

Let \(\eta\) be a unit-intensity Poisson process on \(\mathbb R^d\), and let \(T_m(x)\) be the least Euclidean length of a path from \(x\) through \(m\) distinct process points, with its endpoint free. Then
\[
  \operatorname{Var}T_m(0)\le
  \begin{cases}
  C_2 m,&d=2,\\
  C_d m/\log(2+m),&d\ge3.
  \end{cases}
\]
This is the high-dimensional counterpart of the weaker variance target in [Aldous–Krikun, *Percolating paths through random points*, ALEA **1** (2006), 89–109, Open Problem 4, p. 92](https://alea.impa.br/articles/v1/01-05.pdf#page=4). The authors explicitly focus on \(d=2\) there and ask for \(m^{2/3}\), or just \(o(m)\); neither planar assertion is claimed here. The exact-cardinality path is their Approach 1, p. 90. The BKS/entropy argument is related to [Bernstein–Damron–Greenwood](https://arxiv.org/abs/1901.10325), who prove sublinear variance for the distinct Howard–Newman metric with prescribed endpoints, a free number of hops, and edge costs \(|x-y|^\alpha,\ \alpha>1\). Their replacement argument does not preserve a prescribed cardinality. [Verges, ALEA 22 (2025), Theorem 1.3](https://alea.impa.br/articles/v22/22-27.pdf#page=4) and [the follow-up, Theorems 1.4–1.6 and 1.8](https://arxiv.org/abs/2503.01484) concern the exact inverse path-length-budget formulation: an almost-sure limit, fixed-relative deviations, and concentration on the square-root scale. These do not imply the logarithmic variance saving for the exact-cardinality length proved here. A targeted search did not locate this bound.

## 1. Uniform constant-cost augmentation

Fix \(A,d\) and an arbitrarily large constant \(D\). There is a fixed \(R=R(A,d)\) such that, except on an event of probability \(O_{A,d,D}(m^{-D})\), simultaneously every ordered list of \(m\) to \(2m\) distinct process points connected by a root-started Euclidean polygonal path of length at most \(2Am\), with root in \([-m,m]^d\), has an unused process point at distance at most \(R\) from some listed point. Inserting that point immediately after its neighbor (or at the end) costs at most \(2R\). In particular the property can be iterated for \(o(m)\) successive augmentations of a path initially of length \(Am\). The root is not among the listed process points.

Partition space into half-open cubes \(r(v+[0,1)^d)\), \(v\in\mathbb Z^d\), with \(g=r^d\) a large fixed constant. Declare an index occupied if its cube contains a point. Use only its first two coordinates for nearest-neighbor adjacency; the others specify the layer. The vacancy probability is \(e^{-g}\), independently across all cubes. Points in a cube and a planar neighbor are at distance at most \(2\sqrt d\,r\). Thus failure at radius \(R=2\sqrt d\,r\) implies that all the points of each used cube are used, and every occupied planar neighbor of a used cube is used. The utilized index set is a union of whole, necessarily finite occupied components \(C_i\) in their planar layers. Their external vertex boundaries \(\partial_{\rm ext} C_i\) are vacant and star-connected, the usual square-lattice boundary fact (see [Tímár, *Boundary-connectivity via graph theory*](https://arxiv.org/abs/0711.1713)). Each vacant site is in at most four such boundaries, since it is a nearest neighbor of each corresponding distinct component. A component with external boundary size \(s\) fits in a coordinate rectangle of side lengths at most \(s\): for every distinct row take the next site beyond the row's rightmost component site, which lies on the external boundary, and argue likewise for columns. The boundary is therefore within \(O(s)\) of any component anchor.

Here is a uniform count, not a bound for one prescribed path. All possible anchor indices lie in a fixed index box with \(O(m^d)\) sites. A star-connected boundary of size \(s\) near an anchor has at most \(C^s\) encodings (choose a site within \(O(s)\), then a depth-first traversal in the star lattice). Hence, with failure probability \(O(m^{-D})\), every finite component anchored in the box has \(s\le L=C_{d,D,g}\log m\), by the union bound with vacancy probability \(e^{-gs}\). For a dyadic \(b\in[1,L]\), consider \(j\) components with boundary sizes in \([b,2b)\) visited by some eligible path. Choose their cube anchors at the first entries to these components, and order by those times. The sum of the \(\ell^1\) distances of successive anchor indices is at most \(C_{d,A}m\): in physical space their distances sum to at most the path length in the \(\ell^1\) metric, and then one divides by \(r\ge1\) and adds at most \(dj\) for cell rounding. Thus their outlines have at most
\[
 C m^d \exp\{C_0 b j+C_0j\log(1+m/j)\}                                      \tag{2}
\]
encodings. Here the anchor variation bound follows by distributing a total integer budget \(C m\) among \(d(j-1)\) nonnegative coordinate increments and choosing their signs. The outline choices cost at most an exponential in \(bj\). Constants in the exponential are independent of \(g\ge1\). The count applies to any sublist of components by using its own order of first visits.

In an encoding corresponding to actual components, the distinct outlines together contain at least \(bj/4\) sites. Ignore other encodings. By independence and (2) their simultaneous vacancy has probability at most the product of (2) and \(e^{-gbj/4}\). Choose \(g\) sufficiently large and \(\nu>0\) sufficiently small independently of \(g\). If \(j\ge m e^{-\nu gb}\), then \(\log(1+m/j)\le\log 2+\nu gb\), and the combined exponential is at most \(e^{-gbj/8}\). It follows, choosing \(C_D\) large, that except on an event \(O(m^{-D})\) every eligible path visits at most \(2J_b\) components of this scale, simultaneously over \(b\), where
\[
          J_b=\max\{1,\ m e^{-\nu gb},\ C_D\log m/(gb)\}.
\]
For example, if it visits more, use just a sublist of \(\lceil J_b\rceil\) components in (2). Union over \(O(\log m)\) scales is harmless by increasing \(D\) in the individual estimate.

Each such encoded list lies in the union of \(j\) squares of \(O(b^2)\) cubes in the indicated layers, centered at its anchors; no knowledge of the component's internal holes is used. For each fixed list this union has a Poisson count of mean at most \(C g b^2 j\). Its unconditional exponential-moment upper tail suffices here; there is no need to condition on vacancy since we take a union bound separately over all lists with \(j\le2J_b\). For these lists,
\[
 C_0bj+C_0j\log(1+m/j)\le C_1 gb J_b,
\]
by monotonicity of \(u\log(1+m/u)\) and the definition of \(J_b\). Applying \(\Pr(N\ge s)\le \exp\{-s+(e-1)\mathbb E N\}\) to each deterministic union in (2) shows, with failure probability \(O(m^{-D})\), that their total number of points is at most \(C_2 gb^2 J_b+C_D'\log m\), simultaneously. The coefficient \(C_2\) is independent of \(g\). Summing over the dyadic scales, the part with \(m e^{-\nu gb}\) is at most
\[
 C_2gm \sum_{b\in\{1,2,4,\dots\}} b^2e^{-\nu gb}<m/2
\]
for a sufficiently large choice of the fixed \(g\). The contributions from the other terms are \(O_{g,D}((\log m)^2)\). A failure path would use at least \(m\) points all belonging to these components, a contradiction for large \(m\). This proves the claimed augmentation.

We will also use a uniform bound for the actual unit cubes \(Q_i=i+[0,1)^d\), with counts \(N_i\). Outside a probability \(O(m^{-D})\), \(\max N_i\le C_D\log m\) on every unit cube in the fixed \(O(m)\)-radius region above. Moreover, for every eligible path,
\[
            \sum_{i:\,\text{the path uses a point of }Q_i}
                   N_i\log(N_i+1)\le C m .                                  \tag{3}
\]
Indeed the successive segments, covered by \(O(m)\) balls of fixed radius with successive overlapping interiors, meet an \(\ell^\infty\)-connected unit-cube animal of at most \(C m\) sites (one may enlarge each cover ball to fixed-radius groups of cubes). The number of such animals rooted in the region is polynomial in \(m\) times \(\exp(C' m)\), by depth-first encodings. Independence and \(\mathbb E\exp(\lambda N_i\log(N_i+1))<\infty\) for \(0<\lambda<1\) give an exponential failure bound for (3), choosing \(C\) large. For the maximum bound use the Poisson tail and a union bound. All three good-event conclusions pertain to the original unconditioned process and can be used uniformly even when a path or a cell is selected from it.

## 2. A weighted Poisson cell entropy bound

Let \(f\) be a bounded function of finitely many unit-cube configurations, represented by independent Poisson(1) counts \(N_i\) and iid uniform positions \(U_{i,1},\ldots,U_{i,N_i}\) in each cube. Define \(D_i^- f\) for \(N_i\ge1\) by deleting the last point in its labeled sequence in cube \(i\), with other data unchanged. The contribution for \(N_i=0\) is zero. Let \(\mathcal E_i(f)\) denote
\[
 \mathbb E\left[\sum_{\ell=1}^{N_i}|\nabla_{U_{i,\ell}}f|^2+
                 N_i\log(N_i+1)|D_i^- f|^2\right].
\]
The following one-cell logarithmic Sobolev bound, tensorized, gives \(\operatorname{Ent}(f^2)\le C_d\sum_i\mathcal E_i(f)\). Conditional on the count, the position contribution is the ordinary logarithmic Sobolev inequality of the unit cube (or tensorized interval). For the count use the one-dimensional Hardy criterion [Miclo, Proposition 4](https://perso.math.univ-toulouse.fr/miclo/files/2012/04/Hardy.pdf#page=11) with Poisson masses \(\pi_k=e^{-1}/k!\) and edge conductance \(c_{k-1}=\pi_k k\log(k+1)\) for the edge \(k-1,k\). Its right-tail criterion about median \(1\) is finite since
\[
 \pi([k,\infty))\asymp\pi_k,\quad
 \log(1/\pi([k,\infty)))=O(k\log(k+1)),\quad
 \sum_{j=2}^k c_{j-1}^{-1}=O(c_{k-1}^{-1}).
\]
The left side has just one edge. One can equivalently truncate the half-line with reflecting endpoints; the same bounds are uniform and pass to the limit. The entropy chain rule within a cell uses the count inequality on \(\sqrt{\mathbb E_U f^2}\). Couple the \(k\) and \(k-1\) positions by keeping their first \(k-1\) coordinates fixed, so the reverse \(L^2\) triangle inequality bounds its squared difference by the deletion term. Positions can be realized with an infinite iid list independently of the count; only finitely many coordinates are used for each fixed count.

Denote \(T_z=\min(T_m(z),Am)\), with \(A\) chosen large below, and let \(F=|S|^{-1}\sum_{z\in S}T_z\) for a finite set \(S\) of integer roots in \([-m,m]^d\). These functions depend only on finitely many deterministic unit cubes, since any path below the cap remains within distance \(Am\) of its root. Choose a measurable optimal path for \(T_m(z)<Am\) from the unordered configuration, with a fixed geometric tiebreak. In the capped case set its used-point set empty. The minimization is finite on the relevant region. In fixed labeled positional variables the capped length is a minimum of Lipschitz path lengths, and an active path depends on at most \(m\) points with gradients of norm at most \(2\). At points of differentiability it gives the same derivatives as an active smooth branch (coinciding coordinates are null). Thus the sum of positional energies for \(T_z\) is at most \(4m\).

Deleting a point can only increase the capped cost; the change is zero if that point is unused. On the good event of §1, if the deleted point was used, augment the old path by one unused point and then remove the indicated point by shortcutting. The cost increase is at most \(2R\). Conditional on the unordered point set in cell \(i\), the last point is uniform among its \(N_i\) members, so the indicator that it was used has conditional expectation \(k_i/N_i\), where \(k_i\) is the old path's count in that cell. The good event is unordered. The resulting count energy is at most \(4R^2\mathbb E\sum_i k_i\log(N_i+1)=O(m)\) on that event by (3). On the bad event the squared deletion change is at most \(A^2m^2\); Cauchy–Schwarz and finite second moments of \(N_i\log(N_i+1)\), summed over the \(O(m^d)\) affected cells, make its expectation \(o(1)\) by choosing \(D\) large. Jensen gives
\[
                      \sum_i\mathcal E_i(F)\le C m                            \tag{4}
\]
for arbitrary such finite \(S\), since the individual bound was uniform in \(z\).

## 3. Smearing the root and removing the cap

Use the martingale differences \(V_i\) of \(F\) from exposing whole cells in a fixed order. The Falik–Samorodnitsky inequality (see [Theorem 2.2](https://arxiv.org/abs/math/0512636)) and (4) give
\[
 \operatorname{Var}F\log\!\left[
    \frac{\operatorname{Var}F}{\sum_i(\mathbb E|V_i|)^2}\right]
     \le \sum_i\operatorname{Ent}(V_i^2)
     \le C\sum_j\mathcal E_j(F)\le C m.                                       \tag{5}
\]
For clarity, the first inequality is Jensen under the tilted density \(V_i^2/\mathbb E V_i^2\), followed by the log-sum inequality. For the middle inequality apply the cell entropy bounds and use \(\sum_i\mathcal E_j(V_i)=\mathcal E_j(F)\): each cell-\(j\) gradient or coupled deletion difference is zero for \(i<j\); for \(i\ge j\), in the corresponding squared-difference space the transformed differences are the orthogonal martingale increments exposing the other cells, with the cell-\(j\) variable (or coupled old and deleted versions) first held fixed. This is just commutation of conditioning in different product coordinates, followed by \(L^2\) orthogonality; the weighted count factor depends only on the held-fixed cell. The estimates also apply to weak positional derivatives by differentiation through averaging. We also have \(\operatorname{Var}F\le C m\) directly from (4), by the Poincaré inequality implied by log Sobolev.

If cell \(i\) is independently resampled, write \(F^{(i)}\) for the resulting value. Then \(\mathbb E|V_i|\le \mathbb E|F-F^{(i)}|\). For the one-root model \(T_z\), an increase is zero if the old optimal path uses no point in the changed cell. On the original good event, otherwise augment the old path by \(N_i\) distinct points in the old process and then delete all its points in that cell, using shortcuts. The result uses at least \(m\) points outside the cell, and can be shortened to \(m\). This holds whether or not the added points were in the changed cell: there were only \(N_i\) original points there altogether. The augmentation cost is at most \(2RN_i\); there are \(O(\log m)\) augmentations by the count bound, each staying within the length cap \(2Am\) of §1 even when it exceeds the observational cap \(Am\). This gives
\[
 \mathbb E|T_z-T_z^{(i)}|
 \le C\mathbb E[N_i\,1_{\{i\ {\rm used\ by}\ z\}}]+O(m^{1-D});
\]
apply the same one-sided bound with old and new swapped, both with the same marginal law. For \(T_z=Am\) there is no increase. All errors are uniform in cells and roots. Using (3) and controlling its rare complement by the same Cauchy–Schwarz estimate over the fixed region gives
\[
 \sum_i\mathbb E[N_i\,1_{\{i\ {\rm used\ by}\ z\}}]\le C m .
\]
Choose a translation-covariant tiebreak under integer shifts of both configuration and root, for example path lexicographic coordinates relative to the root. Stationarity gives
\(\mathbb E[N_i1_{\{i\ {\rm used\ by}\ z\}}]=\mathbb E[N_{i-z}1_{\{i-z\ {\rm used\ by}\ 0\}}]\).
Consequently,
\[
  \sum_i\mathbb E|V_i|\le C m,\qquad
  \sup_i\mathbb E|V_i|\le C m/|S|+O(m^{1-D}).
\]
Take \(S=\{0,\dots,\lfloor m^\alpha\rfloor\}^d\) for \(1/d<\alpha<1/2\), possible precisely for \(d\ge3\). Then \(\sum_i(\mathbb E|V_i|)^2=O(m^{2-\alpha d})\). If \(\operatorname{Var}F\le m/\log m\) there is nothing to prove; otherwise the logarithm in (5) is at least \(c\log m\) for large \(m\). Either way \(\operatorname{Var}F=O(m/\log m)\).

Finally \(T_m(z)\) is 1-Lipschitz in the root by changing its first segment, and capping preserves this property. Thus \(\|F-T_0\|_\infty=O(m^\alpha)=o(\sqrt{m/\log m})\), proving the same variance upper bound for \(T_0\). In \(d=2\) take just one root and use the Poincaré bound. To remove the cap, select one point from each successive nonempty unit cube in a fixed row along \(e_1\) until \(m\) points have been selected; the total path length is bounded by the negative-binomial index of the last cube plus \(C_d m\), since horizontal displacements telescope up to \(O(m)\) and transverse jumps are bounded. Hence \(\Pr[T_m(0)>Am]\le e^{-cm}\) for fixed large \(A\), and \(\mathbb E[T_m(0)^4]=O(m^4)\). The \(L^2\) difference between capped and uncapped costs is exponentially small. This completes the stated bounds.
