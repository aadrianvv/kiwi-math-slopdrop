# Sparse Rédei thresholds in arbitrary dimension by weighted plane projections

This addendum uses [the plane interpolation lemma](fuglede-boolean-moments.md) and [the planar classification](fuglede-sparse-redei.md). It is important that the projection step below does **not** apply the planar Boolean argument to a multiset.

Let \(p=2a+1\) be prime, \(r\ge1,\ p\ge 10^6r^4\), \(n\ge2\), and \(U\subset V=\mathbb F_p^n\) have size \(rp\). A projective normal \([u]\in\mathbb P(V^*)\) is balanced if all \(p\) levels contain \(r\) points of \(U\). Write \(Z\) for the balanced normals.

**Theorem.** If \(|Z|\ge a p^{n-2}\), then \(U\) is a disjoint union of full affine lines and crosses. A cross consists of the anchor and one quadratic-character half of each of two distinct affine lines through the anchor, as in the planar classification. If crosses occur, they all share the same two axis directions and have the same ordered pair of character signs up to simultaneous negation, in common axis coordinates.

Unless \(U\) is a disjoint union of \(r\) affine lines (not necessarily parallel), one has
\[
                  |Z|\ \le\ (a+\lfloor r/2\rfloor)p^{n-2}.           \tag{1}
\]
The bound is attained for \(r=1\) and for \(r\ge2\) whenever \(\lfloor r/2\rfloor\mid a\), by the planar examples in any affine two-plane. The factor \(p^{n-2}\) counts projective lifts of each projective normal on that plane, and a normal annihilating the whole plane cannot be balanced. These examples cannot be partitioned into full lines: the supporting lines are all distinct because the planar construction uses distinct values \(x\) and \(1/x\) within their two respective parallel classes; a line outside their supporting lines meets the supports in at most \(2r<p\) points, and a half-line support contains at most \(a+1+2r<p\) selected points.

## 1. Good projections, with the actual multiplicities

Assume \(|Z|\ge a p^{n-2}\). All mixed moments of \(U\) of total degree \(<a\) vanish modulo \(p\). Indeed, for \(j<a\), \(\sum_{x\in U}u(x)^j\) vanishes on at least \((p-1)a p^{n-2}>(a-1)p^{n-1}\) dual vectors. The polynomial zero bound over \(\mathbb F_p\) makes it identically zero; compare coefficients.

Choose an ordered independent pair \(\alpha,\beta\in V^*\) uniformly and let \(\pi=(\alpha,\beta)\). Its \(p+1\) projective normals lift to a uniformly random pencil of \(V^*\). The expected balanced count on the pencil is at least
\[
      (p+1)a p^{n-2}\frac{p-1}{p^n-1} > .49p.
\]
Thus the probability of at least \(p/4\) balanced normals is greater than \(1/4\), using \(p+1\) as maximum. Any two distinct original points collide with probability at most \(p^{-2}\), by the two successive choices of independent forms. If \(m_z=|U\cap\pi^{-1}(z)|\), then \(\mathbb E\sum_z\binom{m_z}{2}\le r^2/2\). Hence with probability greater than \(1/5\) we have
\[
   \text{at least }p/4\text{ balanced normals},\qquad
                  \sum_z\binom{m_z}{2}\le10r^2.                \tag{2}
\]
For such a projection, \(m_z<p\) and \(\sum_z m_z^2\le rp+20r^2<2rp\). In particular all positive weights are nonzero modulo \(p\).

**Claim.** For every projection satisfying (2), its support is covered by at most \(2r\) affine lines, each containing at least \(a+2-2r\) distinct support points.

To verify the claim, retain the weights throughout. Weighted moments through degree \(a-1\) vanish since the projection is linear. Therefore §1 of the planar classification applies to the support: the only change in the evaluation-rank inequalities is to the nondegenerate pairing \((f,g)\mapsto\sum_z m_z f(z)g(z)\). In the individual-component argument the weights on the points carried only by one component become \(m_z(C/C_i)(z)\), again all nonzero. The cardinality on the left of the rank lower bounds is now the support size, **at most** \(rp\), which still forces a minimal curve of degree \(s\le2r\), with each component of degree \(c\) carrying at least \(c(a+2-s)\) distinct exclusive points. Exactly the same Hasse–Weil bound excludes all components other than rational lines and nonsingular projective conics.

For a conic \(Q\), retain the forms \(R_z(u)\) from §2 of the planar classification and write \(M(u)=\sum_{z\notin Q}m_z\chi(R_z(u))\). At each balanced normal outside the at most two exceptional infinity directions, the weighted sum over all points has absolute value at most \(r\) because **the total multiplicity** on each level is \(r\). The on-conic weighted contribution is bounded below by the number of distinct on-conic support points minus two, since each nontangent contributes at least one and tangents contribute zero. This yields
\[
    \sum_{[u]}M(u)^2\ \ge\ (p/4-2)(p+1-5r)^2.
\]
For each off-conic point \(z\) there are at most four off-conic points \(y\), including \(z\), with the same pair of tangent directions, since each direction allows at most two tangent lines. This is a symmetric exceptional relation, hence its total ordered-pair weight is at most \(4\sum_zm_z^2\) by \(2m_zm_y\le m_z^2+m_y^2\). On the remaining pairs the quartic character bound \(3\sqrt p+1\) holds as before. Thus
\[
    \sum_{[u]}M(u)^2\ \le\ 8rp(p+1)+(rp)^2(3\sqrt p+1).
\]
The upper bound is less than \(.01p^3\), the lower greater than \(.2p^3\). This proves the claim without any Boolean assumption on the projection.

## 2. Recovering lines upstairs

Fix any \(x\in U\). For dual vectors \(u\) put \(N_x(u)=|\{y\in U\setminus\{x\}:u(y-x)=0\}|\). In every good projection the image of \(x\) lies on one of the rich lines in the claim; some member of the corresponding pencil therefore has \(N_x(u)\ge .4p\). Choosing a uniform member of the random pencil gives a uniform projective normal, so this event occurs with probability at least \(1/(5(p+1))\). For a uniform vector of \(V^*\), including zero, the probability is at least \(1/(6p)\).

Let \(b_L\) be the number of other selected points on a line \(L\) through \(x\). With the uniform dual **vector**, the indicators of annihilating distinct projective directions are pairwise independent with mean \(1/p\). It follows that
\[
 \frac{(.4p)^2}{6p}\ \le\ \mathbb E N_x^2
   \ \le\ r^2+\frac1p\sum_{L\ni x} b_L^2
   \ \le\ r^2+r\max_L b_L .
\]
Thus each selected point lies on a line containing at least \(p/(50r)\) selected points. There are fewer than \(100r^2\) such lines: \(100r^2\) distinct ones would cover at least \(2rp-\binom{100r^2}2>rp\) points by pairwise intersections of size at most one. Call this covering family \(\mathcal L\), and put \(s=|\mathcal L|\).

## 3. Boolean classification back on the original set

For each \(L\in\mathcal L\), choose for every other \(L'\) an affine hyperplane containing \(L'\) but not all of \(L\), possible since distinct affine lines do not contain each other. Restrict the product of those hyperplane equations to \(L=x_0+T v\), obtaining a nonzero polynomial \(W\) of degree \(\le s-1\). There are more than \(s\) selected points of \(L\), so the reduced polynomial for \(W(T)1_U(x_0+Tv)\) is nonzero. The product cuts out all other selected points, and an affine parameter on \(L\) extends to the ambient space. Thus the original Boolean set and its moments below \(a\) give exactly the line calculation in §3 of the planar classification. The degree inequalities there require \(4s-6<a+1\) and \(2s<p\), both satisfied. Except at the at most \(s-1\) zeros of \(W\), the line contributes either the full value 1 or \((1+\varepsilon\chi(T-b))/2\) for some anchor \(b\) among those zeros. The zeros may include points other than intersections, so they cannot simply be ignored.

Sum these proposed line functions, including half-values at anchors. Off the union of all exceptional locations this equals \(1_U\); actual intersections are among these locations. Both functions annihilate all degrees \(<a\) modulo \(p\). There are fewer than \(s^2<a\) exceptional locations, so an individual one is separable from all others by a product of fewer than \(a\) affine linear forms. This proves equality everywhere, first modulo \(p\), then over the rationals since \(2s<p\). Nonnegativity forces half-values to be paired at common anchors and forbids all other positive overlaps. This is the asserted disjoint union, and the number of full lines plus the number \(h\) of crosses is \(r\).

## 4. Tests on projective normals

Every normal annihilating a support-line direction is unbalanced. Otherwise a full line contributes one point per level. A cross with axis vectors \(v,w\), signs \(\sigma,\tau\), anchor \(P\), contributes
\[
  1+\tfrac12(\sigma\chi(u(v))+\tau\chi(u(w)))\,\chi(z-u(P))
\]
on level \(z\). As in the planar proof, translates of the character at up to \(r\) distinct locations are independent modulo \(p\) by Vandermonde. Thus for balance each group of coincident projected anchors must have zero sum of its coefficients, in the integers. An individual cross has \(a p^{n-2}\) good projective normals, by restricting to its two-dimensional direction span. Apart from at most \(\binom h2(p^{n-1}-1)/(p-1)\) anchor collisions, a balanced normal must be good for every cross.

Here are details of the comparison of two good-normal tests in arbitrary dimension. If the unordered pairs of projective axis directions differ, the product of the two test characters is the character of a product of four linear forms not square up to scalar. Its average on a uniform projective normal is at most
\[
                 \frac{3\sqrt p+1}{p+1}+\frac{12}{p}
\]
in absolute value. Indeed first choose a random pencil as in §1. With probability at least \(1-12/p\), all distinct axis directions among the four have nonzero pairwise nonproportional images under \(\pi\): for any two linearly independent vectors their two images are dependent with probability at most \(2/p\), by first sampling two unrestricted forms and conditioning on their independence (failure for unrestricted forms has probability \(1-(1-p^{-1})(1-p^{-2})\), and conditioning costs a factor at most its reciprocal success probability). Use a union bound over six pairs. On a good pencil apply the projective quartic character bound; on a bad one use 1. The individual quadratic test characters have mean zero. Multiplying the half-indicator bounds as in the plane gives a common-good proportion below \(0.3\). But the assumed balanced count minus the possible anchor collisions gives a proportion above \(0.4\). Thus the axes agree. With common coordinate vectors, differing products of signs give disjoint good sets, so all sign pairs agree up to simultaneous negation.

If \(h>0\), any extra balanced normal must match the positive and negative anchor projections as multisets. If those classes have equal size, fix a positive anchor. Each of the \(h/2\) possible negative partners gives a hyperplane of candidate normals. Of its projective points at most \(p^{n-2}\) remain after discarding those annihilating the first axis (the hyperplane is either that annihilator or meets it in codimension one). There are no extras when the classes have unequal size. This proves (1).

This is a sparse-set statement with fixed point count \(rp\) regardless of ambient dimension. It is not a classification for dense sets, nor does it remove the possibility of skew full lines in dimensions above two.

## Relation to earlier work

For the classical one-line-size planar threshold see [Somlai’s proof of Rédei’s theorem](https://link.springer.com/article/10.1007/s00013-024-01979-x); the equidistributed-direction formulation for larger planar sets is in [Ghidelli](https://www.sciencedirect.com/science/article/pii/S0012365X20300029) and [Kiss–Somlai](https://link.springer.com/article/10.1007/s10623-024-01404-y). The claim here concerns the near-half threshold for the same sparse size in arbitrary ambient dimension. It does not improve the three-dimensional spectral-cardinality exclusion in the first note by itself.
