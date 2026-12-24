# Planar bisection envelopes are not space-filling

**Theorem.** For any Lipschitz \(h:\mathbb S^1\to\mathbb R\), consider the lines
\[
 \ell_\theta=\{x\in\mathbb R^2:x\cdot n_\theta=h(\theta)\},
 \qquad n_\theta=(\cos\theta,\sin\theta),\quad t_\theta=n_\theta'.
\]
The union, over fixed base angles \(\theta\), of **all** limits along sequences
\(\ell_\theta\cap\ell_{\theta+\epsilon_j}\) with \(\epsilon_j\to0\), \(\epsilon_j\ne0\),
has two-dimensional Lebesgue measure zero. In particular this holds for the directional lower quantile lines of every compactly supported planar probability, at every fixed quantile, without regularity or non-atomicity assumptions.

For the area bisectors of a bounded Jordan domain \(\Omega\) which is bisection-convex (every bisector intersects its boundary in exactly two points), the envelope is the compact midpoint locus, even without rectifiability of the boundary. It therefore cannot fill a positive-area set. In addition, if \(r(\theta)\) is the half-length of the area-bisecting chord, then
\[
 \int_0^\pi r(\theta)^2\,d\theta\ \ge\ |\Omega|,
\tag{1}
\]
with equality precisely for centrally symmetric \(\Omega\). The excess is twice the absolute signed winding area of the midpoint locus, with winding area defined by the integral of the winding number, so no rectifiability assumption is needed for this assertion.

**Relation to the original question.** Noah Fechtor-Pradines, [*Bisection envelopes*, Involve 8 (2015), 307–328](https://msp.org/involve/2015/8-2/involve-v8-n2-p11-p.pdf), p. 326, Remark 5.4 asks whether, after dropping a finite-piece smoothness assumption, the bisection envelope can be space-filling. Definition 2.1 on p. 309 uses the limit with \(\theta\) fixed. Definition 2.2 defines bisection-convexity; Proposition 2.5 identifies the midpoint locus under the paper's standing piecewise-\(C^1\), finite-piece assumptions. Theorem 3 gives a winding interpretation in that setting; Theorem 5 and Corollary 5.3 give the corresponding signed-area relation and equality. The theorem above removes all such regularity from the intended space-filling question, and §3 extends that relation to bisection-convex Jordan domains. Even for perfectly smooth families, arbitrary intersections of two *distinct* lines are a different object, not the envelope of Definition 2.1. For a general Lipschitz \(h\), the theorem also does not assert that the closure of the fixed-base limit set is null. For an actual bisection-convex Jordan domain the proved compactness removes this distinction; limits with two moving angles also give the same envelope once \(h\in C^1\).

## 1. A planar Lipschitz line family

In the \((n_\theta,t_\theta)\) coordinates the intersection at angle increment \(\epsilon\) has first coordinate \(h(\theta)\) and second coordinate
\[
 z_\epsilon=
 \frac{h(\theta+\epsilon)-h(\theta)\cos\epsilon}{\sin\epsilon}.
\]
At every differentiability angle the latter tends to \(h'(\theta)\), whereas for every fixed angle all finite limits are bounded in absolute value by the Lipschitz constant \(L\). Let \(E\subset[0,2\pi]\) be the null set of nondifferentiability angles and write the graph of \(h'\) on its complement as a subset of the graph of its bounded Borel extension (a difference-quotient limsup suffices). The graph has planar measure zero by Fubini, and so does \(E\times[-L,L]\). The entire proposed envelope lies in the image of the union of these two null sets by
\[
 (\theta,z)\longmapsto h(\theta)n_\theta+z t_\theta.
\tag{2}
\]
This map is Lipschitz on the compact rectangle in question and therefore sends planar null sets to planar null sets. The argument is planar: the corresponding high-dimensional gradient graph is not automatically controlled by this same dimension count.

For a compactly supported probability, fix \(\alpha\in(0,1)\) and let \(h(\theta)\) be the lower \(\alpha\)-quantile of \(X\cdot n_\theta\), i.e. the infimum height whose lower closed halfspace has probability at least \(\alpha\). If \(|X|\le R\) almost surely, the two projections at angles \(\theta,\theta'\) differ by at most \(R|\theta-\theta'|\) pointwise (taking nearby representatives). If two real random variables differ by at most \(b\), each lower quantile differs by at most \(b\): the CDF of one at \(s+b\) dominates that of the other at \(s\). Hence \(h\) is Lipschitz, including for atomic laws and nonunique quantile cuts. We assert the result for the specified single-valued lower-quantile choice, not arbitrary discontinuous selections.

## 2. Median height and midpoint for rough Jordan domains

The projection of an open connected bounded set is an open interval. Its area distribution along that axis has no atoms (lines have planar measure zero) and is strictly increasing throughout the interval (any nonempty open slab between two interior heights contains an open subset of the domain). Consequently its median height \(h(\theta)\) is unique, and \(h(\theta+\pi)=-h(\theta)\). The previous section already applies to all bounded connected planar domains. Now suppose every area-bisecting line meets the Jordan boundary in exactly two points. Since both open halfspaces contain domain points, an interior path joining them hits the bisector. Its bounded open section on that line then has exactly one component, an open interval whose two endpoints are the two boundary intersections. Denote its half-length by \(r(\theta)>0\).

We verify differentiability without assumptions on the boundary off these lines. Fix \(\theta\), and use the coordinates \(x\) in the \(n_\theta\) direction, \(y\) in the \(t_\theta\) direction. In these coordinates the perturbed line is \(x=g_\epsilon(y)\), where
\[
 g_\epsilon(y)=\frac{h(\theta+\epsilon)-y\sin\epsilon}{\cos\epsilon}.
\]
Equal area on the lower side gives exactly
\[
 \int_{-R}^R\int_{h(\theta)}^{g_\epsilon(y)}
          {\bf 1}_\Omega(x,y)\,dx\,dy=0
\]
with signed inner integrals. By Lipschitz continuity, any sequence of \(\epsilon\)'s tending to zero has a subsequence on which \((h(\theta+\epsilon)-h(\theta))/\epsilon\to c\). Then \((g_\epsilon(y)-h(\theta))/\epsilon\to c-y\) uniformly for \(|y|\le R\). Except at the two boundary intersections, the indicator is locally constant at \((h(\theta),y)\). The inner integrals divided by \(\epsilon\) are uniformly bounded; dominated convergence gives
\[
 \int_{\Omega\cap\ell_\theta}(c-y)\,dy=0.
\]
The section has positive length. Thus \(c\) is uniquely its mean \(y\)-coordinate, and the derivative exists and equals that mean. The mean is continuous in \(\theta\): pull back nearby chords to \(h(\theta_j)n_{\theta_j}+y t_{\theta_j}\) and apply dominated convergence to \({\bf 1}_\Omega\) and \(y{\bf 1}_\Omega\) in the same way. The resulting midpoint
\[
 m(\theta)=h(\theta)n_\theta+h'(\theta)t_\theta
\tag{3}
\]
is continuous and \(\pi\)-periodic. This gives the claimed compactness. Continuous differentiability makes all the same intersection limits with both angles moving agree with (3) at the limiting angle.

## 3. Winding area, multiplicity, and equality

Write \(N(x)\) for the number of unoriented area-bisecting lines through \(x\). For \(x\notin m(\mathbb S^1)\), the zeros of \(a(\theta)=h(\theta)-x\cdot n_\theta\) are simple, because \(a=a'=0\) would give \(x=m(\theta)\). They are finite by compactness, and their number on a half-turn is odd by antiperiodicity (take the initial angle not to be a zero). In complex coordinates, \(m(\theta)-x=e^{i\theta}(a(\theta)+ia'(\theta))\). Each crossing of the positive imaginary axis by \(a+ia'\) is clockwise: at such a crossing \(a=0,a'>0\), so its real coordinate changes from negative to positive. Over a full turn there are \(N(x)\) such crossings, since upward and downward simple zeros alternate. Thus the winding number of the midpoint loop traced **once** on a half turn equals
\[
 w(m,x)=\frac{1-N(x)}2.
\tag{4}
\]
The midpoint loop lies in the simply connected \(\Omega\), so its winding number is zero off \(\Omega\).

For the Lipschitz map (2) on \([0,\pi)\times[-R,R]\), the absolute Jacobian is \(|h'(\theta)-z|\). The area formula with the indicator of \(\Omega\) integrates the number of preimages, which is exactly \(N(x)\), and yields
\[
 \int_{\Omega} N(x)\,dx
 =\int_0^\pi\int_{h'(\theta)-r(\theta)}^{h'(\theta)+r(\theta)}
                         |h'(\theta)-z|\,dz\,d\theta
 =\int_0^\pi r(\theta)^2\,d\theta.
\tag{5}
\]
In particular the winding number is integrable, even if the midpoint locus need not be rectifiable. Combining (4) and (5) proves the stated area identity and (1).

For equality, first note that two nonparallel bisectors intersect in the domain. Otherwise each open chord lies wholly on one open side of the other line. Let these signs be \(\sigma_2,\sigma_1\), respectively, for the first and second chord. The quadrant \((-\sigma_1,-\sigma_2)\) cannot meet \(\Omega\): any interior path to a point on the first chord would have to cross one of the two lines on a portion missing from \(\Omega\), or their intersection. The opposite quadrant \((\sigma_1,\sigma_2)\) contains an open set by taking an interior point of the first chord and moving a little to that side. This contradicts equality of the areas of opposite quadrants, a consequence of the two bisections. If three bisectors are nonconcurrent, their three pairwise intersections therefore lie in \(\Omega\), the edges of the intersection triangle are in the bisecting chord intervals, and its interior lies in \(\Omega\) since \(\Omega\) is simply connected. Order the corresponding normal angles \(\theta_1<\theta_2<\theta_3<\theta_1+\pi\). At an interior point of that triangle the three signs of \(a(\theta_i)\) alternate: among the normals \(n_{\theta_i}\), the middle one is a strictly positive linear combination of the first and third, and the inward normals of the triangle have a positive dependence. Antiperiodicity then gives at least three distinct zeros over the half turn. This yields \(N\ge3\) on a positive-area subset, precluding equality in (5). Hence equality forces all bisectors concurrent at a point \(o\in\Omega\). Every line through \(o\) cuts \(\Omega\) in a single interval, so \(\Omega\) is star-shaped about \(o\). Its radial function \(R(\theta)\) is continuous: convergence of ray directions and compactness give a subsequential boundary endpoint on the limiting ray, and exact uniqueness on the limiting ray makes every such limit the same. Each integral \(\int_\theta^{\theta+\pi} R(s)^2\,ds\) is constant by bisection, so differentiation gives \(R(\theta+\pi)=R(\theta)\). This is central symmetry. Conversely a centrally symmetric domain in this class has all bisectors through its center and equality in (5).

**Further priority.** For ordinary convex bodies, the mean-square section inequality and centrally symmetric equality case already follow from the Chakerian–Goodey literature; see the derivation from Goodey in [Grüne–Klein–Miori–Segura Gomis, 2007, Proposition 3(e)](https://files.ele-math.com/articles/mia-10-17.pdf#page=6). Likewise [Berele–Catoiu, 2022](https://doi.org/10.1016/j.aam.2022.102342) describe the polygonal envelopes, and [the 2024 paper *Envelopes of Bisection Lines of Polygons*](https://dergipark.org.tr/en/pub/iejg/article/1512613) studies smooth/polygonal structure. The new point here is the Lipschitz line-family obstruction and its extension to potentially nonrectifiable bisection-convex Jordan domains, not a new midpoint or convex mean-square formula under their earlier regularity hypotheses. Targeted searches for the exact 2015 space-filling question found no earlier general resolution.
