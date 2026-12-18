# The Fejes Tóth–Heppes finite formula for all sufficiently large numbers of translates

**Theorem.** There is an absolute \(n_0\) such that for every integer \(n\ge n_0\), and every planar convex body \(K\), the total area enclosed by any \(n\) translates of \(K\) is at most
\[
 |K|\left(\left\lfloor\frac{n(n-3)}{6}\right\rfloor+1\right).
\tag{1}
\]
The enclosed set is the union of all bounded complementary components, with no disjointness assumption on the translates. For each such \(n\) equality is attained by the triangular arrangement already constructed by Fejes Tóth–Heppes. In fact if a body attains the universal bound for large \(n\), it must be a triangle. This settles their exact finite formula for all sufficiently large \(n\), not the remaining small values \(n>4\); the threshold here is not effective.

**Primary target and dependencies.** Fejes Tóth and Heppes, [*Regions enclosed by convex domains*, 1966, printed pp.413–417](https://real-j.mtak.hu/5451/1/StudScientMath_01.pdf#page=421): p.413 defines the total not necessarily connected enclosure and permits overlap, and p.417 conjectures the equality in (1) for the supremum over varying unit-area bodies; they prove the \(n=3,4\) cases and the lower bound. We use the [all-hole leading theorem and planar comparison graph](fejes-toth-heppes-dido-sharp-asymptotic.md), the [linear-term theorem and its near-optimal hexagonal frontier](fejes-toth-heppes-dido-linear-term.md), and the [triangular directed optimization](fejes-toth-heppes-dido-triangle-overlapping-eventual.md). A key independent prior is the planar case \(n=2,m=1\) of [Hexagon 2612.00403v1, Theorem 1.1, specifically (1.3)](https://hexagonmath.org/pdf/2612.00403v1), *Sharp stability for the Zhang projection and mixed-volume Bézout inequalities*. We use its linear Hausdorff stability after normalizing a minimum-area enclosing triangle, not a new Zhang stability claim.

Put \(f(u)=u^2/6-u/2+1,\ F_n=\lfloor f(n)\rfloor\), \(D_K=K-K\) and \(c_K=1/(4|D_K^\circ|)\). If the minimum-area enclosing triangle is affinely normalized to a fixed regular triangle \(T\) centered at the origin, write \(\varepsilon=d_H(K,T)\); in particular \(K\subset T\). The cited stability result gives, for \(K\) sufficiently close to \(T\),
\[
 |K|/6-c_K\ge c_*\varepsilon
\tag{2}
\]
with an absolute \(c_*>0\) for this fixed \(T\). In fact \(\Pi K=J(K-K)\), with \(J\) counterclockwise rotation by \(\pi/2\), and writing \(Z=\frac23|K||D_K^\circ|-1\) the left side equals \((|K|/6)Z/(1+Z)\). The prior yields \(\varepsilon\le C Z\). Its planar proof uses the facet-centroid tilt for a minimum enclosing triangle, then a covariogram deficit in neighborhoods of the three edge directions to control integrated distance of the boundary normals to triangle normals. The final boundary-graph tube estimate has zero-dimensional cross section in the plane, and thus recovers vertex loss linearly (their Lemmas 2.1, 3.1 and Proposition 2.2).

## 1. Reduction to one near-hexagonal cycle and to adjacent overlaps

Suppose a sequence with \(n\to\infty\) violates (1). Perturb and slightly enclose each finite arrangement as in the linear companion to obtain a polygonal \(K=K_n\) in generic translation position and the planar comparison graph in the enlarged open union, retaining a portion \(E_n\) of the old chambers outside the enlarged closed union with \(|E_n|>|K|F_n\). This retains any strict gap: for fixed \(n\), the upper approximations contain the old union, and every fixed point of an old bounded chamber is eventually outside the new union. The perturbation/enlargement can be arbitrarily small, so the area in these units can be retained within the original strict gap. If the resulting body is a triangle, the overlapping triangle theorem applies for large \(n\), so we may assume it is not a triangle.

For the optional equality assertion, instead take a sequence of fixed-for-each-\(n\) nontriangular bodies and actual equality arrangements. The same outer and generic approximations can retain
\[
 |E_n|\ \ge\ |K|F_n-o\big(\min(1,n^2\varepsilon)\big)
\tag{1a}
\]
in the eventual minimum-enclosing-triangle normalization. To justify choosing both error scales at once, for each fixed original body, all minimum enclosing triangles of its sufficiently close approximations are uniformly bounded and nondegenerate, by the inner-ball cone bound and any common outer triangle. Subsequence limits are minimum triangles for that fixed body (an arbitrarily slight dilation of any enclosing triangle of the limit body contains the nearby bodies). Affine maps normalizing them are consequently bounded with bounded inverse, and if their normalized Hausdorff distances from \(T\) could tend to zero, the fixed original body would be a triangle. Thus there is a positive lower bound on \(\varepsilon\) for sufficiently small approximations of that particular nontriangle. Choose their retained-area and normalized-area errors below \(n^{-1}\) times the minimum of one and \(n^2\) times this positive lower bound. The \(o(1)\) error in (1a) suffices for the coming near-optimal analysis, before any knowledge of the eventual size of \(\varepsilon\).

Use the near-optimal analysis in the linear companion. The comparison graph has a dominant cyclic block and other blocks of total filled area \(O(1)|K|\); its exterior cycle has \(b=n-O(1)\) sites, and for their oriented center polygon \(P\),
\[
 |E_n|\le \operatorname{SA}(P)-\tfrac n2 |K|+o(n)|K|.
\]
Here \(\operatorname{SA}\) denotes signed area; the polygon may not be simple. The sector and determinant average of that paper is applicable before any quantitative shape normalization. The signed anisoperimetric inequality \(\operatorname{SA}(P)\le c_K\ell_K^2\), \(\ell_K=\sum_i\|d_i\|_{D_K}\le b\), and \(c_K\le |K|/6\) now show
\[
 b=n,\qquad n-\ell_K=o(1),\qquad
 0\le n^2c_K-\operatorname{SA}(P)=o(n)|K|,\qquad
 0\le |K|/6-c_K=o(1/n)|K|.
\tag{3}
\]
In particular no site is outside the cycle, so there are no other relevant cyclic blocks (the block-cut size budget is already saturated). These estimates follow by subtracting the lower bound \(|E_n|\ge |K|(n^2/6-n/2+O(1))\) (for either type of sequence) and noting that losing even one site costs order \(n|K|\). They are valid independent of the affine normalization.

Now normalize a minimum-area triangle to the fixed \(T\). The quoted stability, with (3) and the fixed inner simplex of the facet centroids, gives
\[
 \varepsilon=o(1/n).
\tag{4}
\]
Thus \(|K|\) stays bounded above and below, \(K\to T\), and the estimate in (3) is an ordinary \(o(n)\) error for area. After translations and a subsequence, the site polygon scaled by \(1/n\), with time \(i/n\) at its site \(t_i/n\), converges uniformly to the centered Wulff boundary \(\gamma\) of \(D_T=T-T\) scaled to \(D_T\)-length one. It is traversed once, with unit norm speed and counterclockwise orientation. For completeness: the limiting convex hull has area at least \(c_T\) by containing the scaled filled exterior region before taking the limit, up to adding \(K/n\); its norm perimeter is at most one. Thus equality in the planar mixed-area inequality gives the scaled isoperimetrix. Its six vertices must all be visited, and in its norm their adjacent and nonadjacent distances are \(1/6\) and \(1/3\) respectively. Equality in the length budget forces a cyclic tour of the six vertices; each side velocity is an exposed vertex of \(D_T\) and traces that side linearly. The sign is counterclockwise since uniform convergence and bounded length give convergence of signed area (by integration by parts), and the signed area divided by \(n^2\) tends to \(c_T>0\). All these compactness arguments are the ones in the linear companion applied in the new normalization.

There are eventually no meetings between nonconsecutive enlarged copies: any such pair gives a chord of norm at most one in \(D_K\) with smaller cyclic gap \(2\le k=o(n)\), the latter by injectivity of \(\gamma\) and bounded distance between the unscaled sites. Splitting the signed loop at the chord gives a signed area at most \(c_K[(k+1)^2+(n-k+1)^2]\), strictly below \(n^2c_K-cn\) for an absolute \(c>0\) and large \(n\). This contradicts (3). This same shortcut applies to a single boundary contact. Thus only consecutive pair overlaps can enter the occupation subtractor.

## 2. The exact triangle upper objective as a comparison for arbitrary increments

Let \(\tilde c(d)\) be the positively homogeneous extension of the triangle edge cost: on a side of \(\partial D_T\) it is the affine interpolation of its two endpoints' costs (alternating \(1/3,2/3\)). In each cone between consecutive hexagon vertices this is a linear map and it is globally Lipschitz. Let \(\eta_T(d)=1-\|d\|_{D_T}\) on \(D_T\).

We will use a consequence of the triangular optimization independent of geometric placement. For **any** closed sequence of \(n\) increments \(d_i'\in D_T\), and any absolute fixed \(C>0\), for all sufficiently large \(n\) the following upper holds:
\[
 \operatorname{SA}(d')-|T|\sum_i\tilde c(d_i')
       +|T|+C\sum_i\eta_T(d_i') \ \le |T|F_n .
\tag{5}
\]
Indeed choose the hexagon side cone containing each \(d_i'\), split it into its two adjacent vertex coefficients, and angularly convexify. This bounds the left-hand side by \(|T|\) times (2) of the overlapping triangular theorem, with \(C/|T|\) in place of its fixed overlap allowance. That optimized bound is purely algebraic for every side assignment and works for any fixed allowance constant: a beating solution has total radial deficit \(O(1/n)\) and bounded opposite-pair deviations, so the short closure-preserving transfer toward greater total length wins for all sufficiently large \(n\), after which packing rounding gives \(F_n\). The comparator (5) does not require assembling the new increments into an actual arrangement.

For the true exterior Jordan loop, write \(d_i=t_{i+1}-t_i=a_i-b_i\) with the bend \(q^{\mathrm{bend}}_i=t_i+a_i=t_{i+1}+b_i\), \(a_i,b_i\in K\). The exact turning/sector identity and signed shoelace in the packing proof give
\[
 |E_n|\le \operatorname{SA}(d)+|K|
        -\sum_i\big(S_K(a_i,b_i)+\tfrac12\det(a_i,b_i)\big)
        + 2\sum_i |K\cap(K+d_i)|.
\tag{6}
\]
The restricted cells omit from each occupied sector only overlaps with other copies, now necessarily adjacent; hence the factor two upper is sufficient. Even if a site has nearly collinear incident rays, the turning identity is applied to the actual polygon before making contact estimates; it involves the sectors of same-edge pairs only in (6).

We have \(d_i\in D_K\subset D_T\), and all \(\|d_i\|_{D_T}\to 1\) uniformly, by (3), (4) and the similarity inclusions for \(D_K\) about \(D_T\). As in the overlapping triangle result, for any \(a,b\in T\) of difference \(d\) with \(\|d\|_{D_T}\) close to one, the pair is within \(O(\eta_T(d))\) of the unique pair for \(d/\|d\|_{D_T}\), by the barycentric shared residual. Those limiting ray pairs stay in a compact set away from zero and from coincidence, so the triangle oriented sector costs are uniformly Lipschitz there. Consequently \(S_T(a,b)+\tfrac12\det(a,b)=|T|\tilde c(d)+O(\eta_T(d))\). Also \(|S_K(a,b)-S_T(a,b)|\le |T\setminus K|=O(\varepsilon)\), and the pair overlap in \(K\) is at most the triangle overlap \(|T|\eta_T(d)^2\). Thus (6) implies
\[
 |E_n|\le \operatorname{SA}(d)-|T|\sum_i\tilde c(d_i)
               +|T|+C\sum_i\eta_T(d_i)+O(n\varepsilon)
\tag{7}
\]
with a fixed \(C\). Both summed cost functions are Lipschitz in the individual increments. In particular comparing them to any \(d'\) will cost at most \(C'\sum_i |d_i'-d_i|\).

## 3. A closure-preserving gain at the triangle, uniform relative to the body defect

We construct a closed sequence \(d_i'\in D_T\). For any fixed small \(\alpha>0\), it will have
\[
 \sum_i|d_i'-d_i|=O_\alpha(n\varepsilon),\qquad
 \operatorname{SA}(d')-\operatorname{SA}(d)
  \ge n^2(c_T-c_K)-C_0\alpha n^2\varepsilon-o_\alpha(n^2\varepsilon),
\tag{8}
\]
where \(C_0\) is independent of \(\alpha\). The small error is relative to the actual \(\varepsilon>0\), even when it tends to zero very rapidly.

Use the same origin in the site plane as for \(\gamma\). Put \(Q_i=J(t_i+d_i/2)/n\). For any closed changes \(\Delta_i\), differentiation of the signed area \(\frac12\sum_{i<j}\det(d_i,d_j)\) gives
\[
 \operatorname{SA}(d+\Delta)-\operatorname{SA}(d)
       =n\sum_i Q_i\cdot\Delta_i
           +\tfrac12\sum_{i<j}\det(\Delta_i,\Delta_j).
\tag{9}
\]
Indeed the linear coefficient is \(J\) times the original edge midpoint; a common translation cancels because \(\sum_i\Delta_i=0\). The quadratic term is \(O((\sum|\Delta_i|)^2)\). We have \(Q_i\to q(i/n)\) uniformly with \(q=J\gamma\), up to a cyclic starting parameter.

Write \(h=h_{D_T}\) and \(g=h_{D_T}-h_{D_K}\). Then \(0\le g\le C\varepsilon\) on every fixed bounded set. The six transition times of \(\gamma\) divide its exposed limiting velocities into the cyclic vertices \(v_j\) of \(D_T\). Exclude the parameter windows of radius \(\alpha\) about the six transitions. At every nonexcluded index, \(Q_i\) is eventually in the interior of the normal cone of the appropriate \(v_j\), uniformly away from its boundary. The projected distance to \(v_j\) controls its Euclidean distance: \(Q_i\cdot(v_j-d_i)\ge c_\alpha|v_j-d_i|\). Move \(d_i\) toward \(v_j\) along their segment by precisely the amount that achieves projected gain \(g(Q_i)\), feasible because \(Q_i\cdot d_i\le h_{D_K}(Q_i)\). This move has size \(O_\alpha(\varepsilon)\). If the projected distance is zero then so is the requested gain, and the move is zero. Initially make no move in the excluded windows. These moves have sum vector \(R=O_\alpha(n\varepsilon)=o_\alpha(1)\).

We correct this vector exactly, using four reserved indices. At a transition from exposed vertex \(v_j\) to \(v_{j+1}\), choose an index approaching that time from before with displacement tending to \(v_j\), and another from after with displacement tending to \(v_{j+1}\). These choices exist by the support-deficit telescoping of the linear proof: on every fixed small interval just before or after the transition almost all edge displacements converge in empirical measure to its exposed vertex, so a diagonal choice gives the two indices. They lie in the excluded windows. The exact tangent direction \(w=v_{j+1}-v_j\) can be added with a uniformly small **positive** coefficient to any point of \(D_T\) sufficiently close to \(v_j\): the common supporting facet stays unchanged, its other incident facet is relaxed, and every nonincident facet has uniform strict slack there. Similarly \(-w\) is feasible at a point close to \(v_{j+1}\). Choose two distinct transitions with independent tangent vectors and use their reserved pairs to represent \(-R\) by nonnegative moves in the four signed directions, of total size \(O(|R|)\). All coefficients tend to zero, so these exact moves stay in \(D_T\) and close the full sequence. At each chosen transition the limiting \(q\) is orthogonal to the corresponding \(w\), because it supports the common facet. Therefore the total effect of the reserve moves on the linear term in (9) is \(o_\alpha(n^2\varepsilon)\), whereas the nonexcluded moves give \(n\sum_{\rm safe} g(Q_i)\). The quadratic term is \(O_\alpha(n^2\varepsilon^2)\).

On the safe intervals, \(g\) is a linear function minus a convex function, hence concave on the corresponding normal cone. Its bound \(O(\varepsilon)\) on a fixed compact neighborhood in that cone gives Lipschitz constant \(O_\alpha(\varepsilon)\) on the safe compact subset (one-dimensional secants in a fixed-width neighborhood suffice). Thus replacing \(Q_i\) there by \(q(i/n)\) and taking Riemann sums incurs \(o_\alpha(n\varepsilon)\); the latter also follows directly from piecewise linear \(q\) and the same Lipschitz bound. The excluded windows lose at most \(C_0\alpha\varepsilon\) in the integral, with an absolute \(C_0\), since the number of windows is six and \(\sup g(q)\le C\varepsilon\). Hence the lower bound in (9) is
\[
 n^2 \int_0^1 g(q(t))\,dt-C_0\alpha n^2\varepsilon-o_\alpha(n^2\varepsilon).
\tag{10}
\]

Here is the exact first variation in the actual coordinate and area units. Let \(V=|D_T^\circ|\) and \(\lambda=1/(2V)\). The normalized Wulff curve \(\gamma\) is \(\partial(\lambda J D_T^\circ)\), so \(q=J\gamma\) traverses \(\partial(\lambda D_T^\circ)\) in the positive direction (central symmetry removes the minus sign). At regular times \(\|\gamma'(t)\|_{D_T}=1\), and \(q(t)\cdot\gamma'(t)=\lambda\), since the outward normal to the counterclockwise Wulff edge is proportional to \(-J\gamma'(t)\) and its support value equals \(\lambda\|\gamma'(t)\|_{D_T}\). Therefore
\[
 \det(q(t),q'(t))=\lambda,\qquad
 q(t)=\lambda u(\theta)/h(u(\theta)),\qquad
 dt=\lambda h(u(\theta))^{-2}\,d\theta .
\]
These identities hold on the open sides and hence integrate over the full curve. By homogeneity of \(g\), this gives \(\int_0^1 g(q(t))\,dt=\lambda^2\int_{\mathbb S^1}g(u)h(u)^{-3}\,du\). The planar polar area formula
\[
 |D_K^\circ|-V=\tfrac12\int_{\mathbb S^1}\big((h-g)^{-2}-h^{-2}\big)\,du
                =\int_{\mathbb S^1}g h^{-3}\,du+O(\varepsilon^2)
\]
uses the uniform positive inradius. Taking the reciprocal \(c=1/(4|D^\circ|)\) shows that the time integral equals \(c_T-c_K+O(\varepsilon^2)\). This proves (8).

## 4. Conclude, including strictness away from triangles

Combining (7), (5) for the new closed \(d'\), and (8), the cost changes \(O_\alpha(n\varepsilon)\) are negligible relative to \(n^2\varepsilon\). Thus
\[
 |E_n|\le |T|F_n - n^2(c_T-c_K)
               +C_0\alpha n^2\varepsilon+o_\alpha(n^2\varepsilon).
\]
Since \(c_T=|T|/6\), \(F_n\le n^2/6\), and \(|K|\le |T|\), the first two terms are at most
\[
 |K|F_n-n^2(|K|/6-c_K).
\]
Choose a fixed \(\alpha>0\) so small that \(C_0\alpha<c_*/2\), and then take \(n\) large. Inequality (2) forces \(|E_n|<|K|F_n\) whenever \(\varepsilon>0\), contrary to the retained strict violations. This proves (1) eventually. More precisely we have \(|E_n|\le |K|F_n-(c_*/3)n^2\varepsilon\) along the selected subsequence for large \(n\). This also contradicts the equality-sequence retention (1a). Thus equality in the varying-body problem eventually requires a triangle. The upper theorem (1) uses only strict violations and does not require this equality refinement.

**Scope and priority.** This is the original unrestricted formula for large \(n\) only. The original lower bound, the existing Zhang inequality, and the recent explicit stability estimate are credited separately; the new step is the signed-area comparison to a triangle with a closure repair at the Wulff transitions, at the relative defect scale. No claim about a finite threshold value or verification of all remaining \(n\) is made.
