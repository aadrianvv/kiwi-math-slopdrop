# Euclidean simplices: the endpoint heat exponential and its exact polynomial power

Proposed companion, 18 December 2026. Keep the simplex notation and signed erosion formula from [the sharp-exponent manuscript](mardby-rowlett-dirichlet-simplex-sharp-heat-trace.md). The literal [Mårdby–Rowlett, Conjecture 6.2, p. 36](https://research.chalmers.se/publication/549109/file/549109_Fulltext.pdf#page=37) asks for the **supremum** exponential rate. Unlike that rate alone, the result below also proves the big-O estimate at the supremum and sharpens it by the exact polynomial power, without claiming a leading coefficient. These are the same problem package.

For each cyclic order \(\pi\) of the \(N=d+1\) facets use the partial sums \(s_i\) of the \(w_i=A_i n_i\), as in (5) of the first manuscript. Let \(R_\pi,c_\pi\) be the radius and center of their minimum enclosing ball, and let \(m_\pi\) be the number of partial sums on that sphere (including a contact assigned zero weight in a barycenter of the center). Let
\[
 R_*=\max_\pi R_\pi,\qquad m=\max\{m_\pi:R_\pi=R_*\}.
\]
For every fixed full-dimensional Euclidean simplex of dimension \(d\ge1\), as \(t\downarrow0\),
\[
 \left|(4\pi t)^{d/2}T_P(t)-V\,\mathbb E(1-Z_t)^d\right|
 \asymp_P t^{\,d-m/2} e^{-L(P)^2/(4t)},\qquad L(P)=dV/R_* .
 \tag{1}
\]
For triangles the normalized remainder has power \(1/2\) at acute and right triangles and power \(1\) at strictly obtuse triangles. A right triangle has three sphere contacts even though its enclosing-disk center uses only its two diameter endpoints; this is why zero-weight contacts cannot be omitted.

## Variance geometry of the bridge field

Put \(X=Q(\operatorname{conv}B([0,1]))\), so \(X=\sup_{\mathbf t}\sum_{i=1}^{N} w_i\cdot B(t_i)\). Regard the bridge as continuous on the circle, with \(B(0)=B(1)=0\). In one cyclic order \(\pi\), use the starting time \(\tau\in[0,1]\) and the nonnegative cyclic gaps \(\ell_i\) (the gap after facet \(\pi(i)\)), whose sum is one. Any \(d\) facet normals are independent, hence the \(N\) partial sums are affinely independent. The variance of the centered Gaussian field is independent of the starting time:
\[
 \sigma_\pi^2(\ell)=\sum_i\ell_i|s_i|^2-\left|\sum_i\ell_i s_i\right|^2 .
 \tag{2}
\]
Indeed, representing \(B(t)=W(t)-tW(1)\), the integrand in the Brownian stochastic integral for the field is the function with jumps \(-w_i\) at the labeled times, minus its mean. It takes the values \(-s_i\) on the gaps up to an additive constant. This remains true for time tuples that cross the chosen time origin; a cyclic shift translates and permutes the partial sums and does not alter (2).

Let \(\ell^*\) be the unique nonnegative barycentric representation of \(c_\pi\) on these points. It exists by the minimum enclosing ball contact property and has zero weights off the sphere. Then
\[
 R_\pi^2-\sigma_\pi^2(\ell)
 =\left|\sum_i(\ell_i-\ell_i^*)s_i\right|^2
   +\sum_i\ell_i(R_\pi^2-|s_i-c_\pi|^2).
 \tag{3}
\]
The quadratic term is \(\gtrsim_P\|\ell-\ell^*\|^2\). Each coefficient in the last sum that is not zero is bounded below by a positive constant for this simplex and order. In particular the largest variance is \(R_\pi^2\). Choose each cyclic starting label by putting a positive-weight contact gap last, so that the \(d\) independent gap coordinates include exactly \(m_\pi-1\) sphere contacts.

## Sharp polynomial bounds on the Gaussian tail

We prove, as \(u\to\infty\),
\[
 \Pr(X>u)\asymp_P u^m e^{-u^2/(2R_*^2)}.
 \tag{4}
\]

**Upper bound.** In each cyclic order cover the shift coordinate and \(d\) independent gap coordinates by boxes of side \(u^{-2}\), choosing one parameter anchor in every nonempty box. Across a box, all corresponding labeled times move by \(O_P(u^{-2})\) in circular distance. For a box with anchor variance \(v_0\ge R_*^2/2\), regress the field on the scalar Gaussian anchor \(G_0\): \(G_\mathbf t=a_\mathbf t G_0+Z_\mathbf t\), the whole residual independent of \(G_0\). Brownian-bridge covariance is Lipschitz in the time variables, also in circular distance since it is zero at both endpoints. Thus \(a_\mathbf t=1+O_P(u^{-2})\) uniformly. The residual variances are \(O_P(u^{-2})\), by comparison with \(G_\mathbf t-G_0\). The expectation of the supremum of the absolute residual is \(O_P(u^{-1})\): the corresponding increments of \(B=W-tW(1)\) are on \(O_P(u^{-2})\) windows about the fixed labeled times. For a window crossing the time origin use the two endpoint windows and \(B(0)=B(1)=0\). Brownian scaling and the usual maximal bound on a window give \(O_P(u^{-1})\); the regression correction adds only \(O_P(u^{-2})\mathbb E|G_0|\). Gaussian concentration for the supremum of the field with both signs now gives uniform subgaussian tails for \(Y=u\sup_\mathbf t|Z_\mathbf t|\).

The box exceedance probability is bounded by
\[
 \mathbb E\Pr((1+C u^{-2})|G_0|>u-Y/u\mid Y)
 \le C_P u^{-1} e^{-u^2/(2v_0)} .
\]
Indeed \(Y>u^2/2\) has probability \(O(e^{-c u^4})\); on the complement apply the ordinary Gaussian tail bound at a threshold at least of order \(u\) and bound the correction to its exponent by \(C_P(1+Y)\), whose exponential moment is uniform. Boxes with smaller anchor variance have field variance \(\le3R_*^2/4\) for large \(u\), and bounded expected supremum, so their combined bound by Gaussian concentration and polynomially many boxes is exponentially negligible.

For a given order, (3) bounds the sum of the remaining exponentials over the grid by \(e^{-u^2/(2R_\pi^2)}\) times \(O_P(u^{m_\pi+1})\). In detail, a shift index contributes \(O(u^2)\). Each free contact-gap index contributes \(O_P(u)\) by summing a Gaussian in its distance from \(\ell_i^*\) on a grid of spacing \(u^{-2}\). A noncontact index contributes \(O_P(1)\) by summing \(e^{-c_P u^2\ell_i}\); all coordinates are nonnegative. All these bounds hold for any choices of box anchors. Multiplying by \(u^{-1}\) from the box bound and summing the finitely many orders proves the upper estimate in (4); any smaller \(R_\pi\) absorbs its polynomial.

**Lower bound.** Fix a maximizing order with \(m_\pi=m\), cut at a positive-weight gap as above, and set all noncontact gaps to zero. The last gap is dependent, and remains positive when each of the \(m-1\) other contact gaps ranges over an interval of size \(c/u\) within \(O(1/u)\) of \(\ell_i^*\); use a nonnegative one-sided interval for a zero-weight contact. By (3) all these fields have variances at least \(R_*^2-C/u^2\). At least two gaps have positive optimal weights (the enclosing-ball center cannot be a sphere point), so the first and last labeled times in this chart have a fixed positive separation at the optimum. Allow the starting time to range over a sufficiently small fixed interior interval so that no time wraps around 1 and the two extreme labeled time windows are disjoint throughout the chart. Take grid mesh \(H/u^2\) in the \(m-1\) free gaps and the starting time, with \(H\) a sufficiently large fixed number to be chosen below. This gives \(\asymp_P u^{m+1}\) grid points; the implicit lower constant can depend on \(H\).

For any two tuples in this chart the field difference has variance
\[
 \int_0^1 |F(s)|^2\,ds-\left|\int_0^1F(s)\,ds\right|^2,\qquad
 F(s)=\sum_i w_i(\mathbf1_{\{s\le t_i\}}-\mathbf1_{\{s\le t_i'\}}).
\]
Nonzero partial coefficient patterns in \(\{-1,0,1\}^{N}\) give nonzero \(F\) unless all coefficients are equal, since the sole relation among the \(w_i\) is their sum. The disjoint extreme time windows exclude a common nonzero coefficient at any \(s\). Hence \(|F|\ge c_P>0\) almost everywhere on the union of the individual time-difference intervals. Write its total length as \(D\); then the first term is \(\ge c_P^2D\) and the mean-square subtraction is \(O_P(D^2)\). Choosing the fixed shift interval sufficiently short gives a variance lower bound \(\gtrsim_P D\gtrsim_P\|\mathbf t-\mathbf t'\|_\infty\). Since the individual time coordinates determine the shift and successive gaps, the latter distance is at least \((H/(2u^2))\|\mathbf k-\mathbf k'\|_\infty\) for distinct grid indices.

Each individual exceedance thus has probability at least \(c_P u^{-1}e^{-u^2/(2R_*^2)}\) from its variance lower bound and the Gaussian tail estimate. Joint exceedance implies that the arithmetic mean of the two field values exceeds \(u\). Its variance is at most \(R_*^2-c_P\|\mathbf t-\mathbf t'\|_\infty\), by the preceding variance difference bound. Its Gaussian tail gives joint probability at most
\[
 C_P u^{-1}e^{-u^2/(2R_*^2)}e^{-c_P H\|\mathbf k-\mathbf k'\|_\infty}.
\]
The sum of this last factor over nonzero grid differences in \(\mathbb Z^{m}\) can be made smaller than half the individual lower-bound coefficient by one fixed large \(H\). Bonferroni over the grid proves the lower estimate in (4), even when some of the actual labeled times tie.

## From (4) to the heat remainder

By the exact signed simplex formula, the absolute normalized remainder is \(V\mathbb E(X/u-1)_+^d\) for \(u=dV/\sqrt{2t}\). For the upper bound, use the tail integral
\[
 \mathbb E(X/u-1)_+^d=\frac{d}{u^d}
 \int_u^\infty (s-u)^{d-1}\Pr(X>s)\,ds
\]
and substitute \(s=u+y/u\) in (4). It gives \(O_P(u^{m-2d}e^{-u^2/(2R_*^2)})\). For a matching lower bound restrict to \(X>u+1/u\), apply (4) at that threshold, and use the overshoot \(\ge u^{-2}\) in \(X/u-1\). The rate becomes \(L(P)^2/(4t)\) by the geometric formula in the first manuscript. This proves (1) and in particular the claimed endpoint \(O(e^{-L(P)^2/(4t)})\) for the normalized remainder. No Neumann assertion or general-polytope polynomial power is made.

**Priority boundary.** The bridge and erosion identity, known flat heat coefficients, and shortest-geodesic lengths have the priors recorded in the first manuscript, especially [Hu's planar work](https://hexagonmath.org/pdf/2612.02166v1) and [Durso's thesis](https://dspace.mit.edu/handle/1721.1/84196). Exact formulas in the integrable planar cases are already prior. The additional assertion here is the two-sided polynomial factor for arbitrary-dimensional simplices, including nonintegrable triangles, from the enclosing sphere's number of contact points and exact-rate Gaussian box estimates. This is not a new orbit characterization or a leading-constant asymptotic.
