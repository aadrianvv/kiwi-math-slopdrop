# Interior periodic outer billiards for every sufficiently small fixed polygon shape in the hyperbolic plane

**Theorem.** Fix an arbitrary full-dimensional compact convex Euclidean polygon \(P\subset\mathbb R^2\), with no restriction on parallel sides, symmetry or number of vertices. In the Klein disk for curvature \(-1\), use \(\delta P\) as the outer billiard table, for all sufficiently small \(\delta>0\) (depending on \(P\)). Then there is a nonsingular **interior hyperbolic** periodic orbit. It can be chosen so that its \(T^2\)-polygon winds once around the table and its return is a nonidentity elliptic isometry, hence has an isolated fixed point in its itinerary cell. For any fixed \(N\), there are at least \(N\) distinct such orbits for all sufficiently small \(\delta\). Here “interior” means points in \(\mathbb H^2\) outside the table, not on the ideal circle.

This is the small-similar-copy regime of Tabachnikov's named hyperbolic conjecture, [final *A proof of Culter's theorem* (2007), Remark 6](https://citeseerx.ist.psu.edu/document?doi=12968cd515a481a40427f8f440fe1032373531c3&repid=rep1&type=pdf#page=6) and [*A Baker's Dozen of Problems* (2015), Conjecture 2](https://amj.math.stonybrook.edu/html-articles/Files-2015-2024/14-01/). The [2007 arXiv version](https://arxiv.org/pdf/0706.1003) gives the Euclidean Culter construction and does not include that final remark. [Dogru–Tabachnikov (2003)](https://doi.org/10.1070/RD2003v008n01ABEH000226) established the large-table ideal-orbit regime, studied right-angled regular polygons and provided triangular criteria; [Doğru–Otten (2011)](https://www.ajuronline.org/uploads/Volume%2010/Issue%201/101A-Do%C7%A7ruArt.pdf) gives the regular-size classification and recalls the triangle formulas. Culter's 2007 Euclidean word is the exact ancestor of the construction below. The first-curvature return and its center inside \(P\), which selects an admissible Euclidean member of the periodic cell, are the distinct part. I found no earlier curvature perturbation result for every fixed polygon shape in a targeted search. No assertion for an arbitrary given size or for a universal \(\delta_0\) over varying shapes.

## 1. An admissible Culter word, with parallel faces allowed

Fix counterclockwise quarter-turn \(J\), cross product \(x\wedge y=(Jx)\cdot y\), and take the support rule with \(P\) to the left of the oriented step \(x\mapsto 2a-x\). We may discard collinear nonvertex labels. Let \(D=P-P\) and let \(R=\{y:h_D(Jy)\le1\}\), a centrally symmetric polygon centered at \(0\), oriented clockwise. In each open directional sector for \(y\), let \(a,b\) be the unique maximizer and minimizer of \((Jy)\cdot p\) on \(P\). The selected two Euclidean half-turns at large multiples of \(y\) are about \(a,b\) in that order, so \(v=2(b-a)\) is their two-step displacement. The corresponding facet of \(R\) has outward normal \(-J(a-b)\) and clockwise side direction \(v\). List the vectors and ordered pairs along a half-turn as \(v_i=2(b_i-a_i)\), \(1\le i\le k\), with side increments \(s_i v_i\), \(s_i>0\). On the other half the pairs are exactly \((b_i,a_i)\) in the same order, with opposite side increments.

Take arbitrarily large \(q\) and positive integers \(p_i\) with \(p_i-q s_i=o(1)\) simultaneously, by recurrence of the integer orbit \((q s_i)\) modulo \(\mathbb Z^k\) (the periodic case equally gives arbitrarily large exact hits). The closed centrally symmetric polygon \(Q_q\) with the \(2k\) consecutive sides \(w_i=p_i v_i,-w_i\) in that order and center \(0\) has vertices within \(o(1)\) of the corresponding vertices of \(qR\): start at \(-\frac12\sum_i w_i\) and sum increments. We will translate its center by some \(O_q\to O_*\in\operatorname{int}P\). The following proves admissibility for **any** such centers, once \(q\) is large.

At a turning vertex choose positively oriented orthonormal coordinates with the limiting ray the positive horizontal axis. Let \([L,H]\) be the vertical projection of \(P\), \(L<H\). At a break, the upper support face at \(H\), the lower support face at \(L\), or both, are edges parallel to the ray; a face may be a singleton. Write \(x=(r,t)\) with \(r\to+\infty\), \(t\) uniformly bounded. The first chosen support is on the upper face, at its left endpoint if \(t>H\), right endpoint if \(t<H\). Indeed all inequalities from vertices strictly below have strictly dominant order-\(r\) term, while for a site on the top line the left support test reduces to \((t-H)(p_x-a_x)\ge0\). The first reflected point has coordinates \((-r+O(1), 2H-t)\); its next support is on the bottom face at its left endpoint if \(2H-t>L\) and its right endpoint if \(2H-t<L\), by the same test. Thus the outgoing, clockwise sector's pair (top-right, bottom-left) is valid when \(t<H\), and the incoming sector's (top-left, bottom-right) is valid when \(t>2H-L\). A singleton endpoint poses no restriction, and equalities are not needed.

The turn of \(O_q+Q_q\) is at a point with \(t=O_q\cdot n+o(1)\in(L,H)\), where \(n\) is the vertical unit vector for this ray. Its previous two-step starting point, one \(v\) back on the old side, has height \(t+2(H-L)>2H-L\). So the last old pair and first new pair are both strictly valid, even with two parallel support edges. Since the two-step itinerary cell of a fixed pair \((a,b)\) is convex (intersection of affine half-planes expressing that \(x\) supports at \(a\) and \(2a-x\) supports at \(b\)), all the steps between these endpoints on a side are valid. This proves the word
\[
 (a_1,b_1)^{p_1}\cdots(a_k,b_k)^{p_k}(b_1,a_1)^{p_1}\cdots(b_k,a_k)^{p_k} \tag{1}
\]
gives a nonsingular Euclidean orbit of \(T\) with \(T^2\)-polygon \(O_q+Q_q\). In particular no distinct-direction assumption remains from the exposition of Culter's proof.

## 2. First curvature derivative of the return word

Work on the Klein disk of curvature \(-\varepsilon\), radius \(\varepsilon^{-1/2}\), keeping \(P\) in fixed Euclidean coordinates. Homothetic coordinate scaling by \(\sqrt\varepsilon\) identifies this model with the curvature-\(-1\) disk and sends \(P\) to \(\sqrt\varepsilon P\). Write \(H_a^\varepsilon\) for the hyperbolic half-turn about \(a\), with \(H_a^0(x)=2a-x\). Its projective formula is
\[
 H_a^\varepsilon(x)=
 \frac{2a(1-\varepsilon a\cdot x)-(1-\varepsilon |a|^2)x}
 {1+\varepsilon |a|^2-2\varepsilon a\cdot x},
\]
obtained by fixing the timelike axis \((1,a)\) and reversing its Lorentz-orthogonal complement for the form \(\operatorname{diag}(-1,\varepsilon,\varepsilon)\); it is analytic through \(\varepsilon=0\) near any fixed compact set. For a fixed pair \(a,b\), \(G^\varepsilon=H_b^\varepsilon H_a^\varepsilon\) is a pure translation along the geodesic line \(ab\), with \((G^\varepsilon)^{-1}\) the reversed pair. Its time-one vector field is
\[
 V^\varepsilon(x)=v+\varepsilon\big[v_1+(v\wedge c)Jx-(v\cdot x)x\big]+O(\varepsilon^2),\qquad v=2(b-a), \tag{2}
\]
where \(v_1\) is a constant vector and \(c\) can be any point on \(ab\) (use its midpoint). To verify this, a Lorentz generator
\[
 \begin{pmatrix}0&\varepsilon u^T\\u&\omega J\end{pmatrix}
\]
induces the Klein vector field \(u+\omega Jx-\varepsilon(u\cdot x)x\). Preserving the axis means \(u\parallel ab\) and \(\omega=\varepsilon(u\wedge c)\): rotate to a horizontal axis of height \(c_y\), where the normal component is \(u_y(1-\varepsilon c_y^2)+(\omega-\varepsilon u_xc_y)x_1\). With \(u\) the oriented horizontal unit direction this generates the one-parameter translations of that axis; the affine axis coordinate \(s\) rectifies by \(\int_0^s (1-\varepsilon c_y^2-\varepsilon r^2)^{-1}\,dr\). Choose its flow time by sending \(a\) to \(H_b^\varepsilon(a)\) in this coordinate. The time is analytic near zero and its zero-curvature velocity is \(2(b-a)\); this proves (2). The other half of (1) uses exactly the same generator with sign reversed, so all \(v_1\) terms cancel.

Let \(F_\varepsilon\) be the return of the formal word (1), before checking the perturbed itinerary. At \(\varepsilon=0\), \(F_0\) is the identity on the whole affine plane. Let the Euclidean word polygon starting at \(x\) have center \(O\); write its path \(X=O+y\), \(y\in\partial Q_q\) clockwise, and \(c_i=(a_i+b_i)/2\) on the edge corresponding to pair \(i\), with the same value on the opposite edge. The derivative \(D_\varepsilon F_\varepsilon|_0\) is the sum of the vector-field perturbations along the Euclidean path: all intervening zero-curvature flow derivatives are identities. By (2) it is
\[
 \oint\big[(dX\wedge c_i)JX-(dX\cdot X)X\big]
   =J\left[A_q O+\oint_{\partial Q_q}y\,(dy\wedge c_i)\right], \tag{3}
\]
where \(A_q\) is the signed area of \(Q_q\). Indeed \(\oint dy\wedge c_i=0\) by opposite pairing. The second term on the left integrates by parts to \(\tfrac12\oint|X|^2dX\), and central symmetry kills the parts \(|y|^2,|O|^2\); the remaining \(\oint(O\cdot y)dy=A_q J O\) is the usual planar area identity. Hence the first curvature derivative has exactly one zero, at the center
\[
 O_q=-A_q^{-1}\oint_{\partial Q_q}y\,(dy\wedge c_i), \tag{4}
\]
with invertible \(x\)-derivative \(A_qJ\).

## 3. The selected center is admissible, and an actual orbit persists

As \(Q_q/q\to R\), edgewise with matching labels, formula (4) converges to its counterpart on \(R\). Define \(h_o(\xi)=(h_P(\xi)-h_P(-\xi))/2\) and \(H(y)=h_o(Jy)\), continuous homogeneous and piecewise linear. On each sector \(\nabla h_o(Jy)=c(y)=(a+b)/2\). Along each facet of \(R\) therefore \(dH=dy\wedge c_i\). Integration by parts and oriented Green's formula give
\[
 O_*=-A_R^{-1}\oint_{\partial R}y\,dH
     =A_R^{-1}\oint_{\partial R}H\,dy
     =\frac1{\operatorname{area}(R)}\int_R J\nabla H\,dy
     =\frac1{\operatorname{area}(R)}\int_R c(y)\,dy . \tag{5}
\]
The signed \(A_R\) cancels the clockwise orientation. The integrand is a midpoint of two points of \(P\). For each supporting line of \(P\) at least one vertex is off that line; on a positive-angle sector that vertex is a unique supporting point and the midpoint is strictly on the inner side. The average is therefore in the **interior** of \(P\).

Choose \(q\) large enough that (4) tends sufficiently close to (5) and the vertex errors \(o(1)\) are small relative to the (finitely many) strict projection intervals in §1. Then the unique zero \(x_q\) of (3), whose word center is \(O_q\), is strictly admissible at curvature zero. The analytic map \((F_\varepsilon(x)-x)/\varepsilon\) extends through zero to (3). The invertible derivative \(A_q J\) gives a fixed point \(x_\varepsilon\to x_q\) for all sufficiently small \(\varepsilon>0\). Since the finite itinerary had strict support inequalities, they persist by continuity in Klein coordinates (hyperbolic lines are chords and preserve the same side test). Thus this is an actual periodic point of the outer billiard, away from discontinuities and far inside the radius-\(\varepsilon^{-1/2}\) disk for small \(\varepsilon\). Its derivative differs from the identity by \(\varepsilon(A_qJ+o(1))\); the return is an orientation-preserving hyperbolic isometry with an interior fixed point, so it is nonidentity elliptic and the fixed point is isolated. The two-step polygon remains outside the table and retains the once-around winding of the Euclidean convex polygon. The strict support tests and nonsingular fixed-point equation also give stability under sufficiently small changes of the hyperbolic table at that curvature.

For several orbits choose finitely many \(q\)'s arbitrarily large and sufficiently separated: the Euclidean even trajectories lie at distances \(\asymp q\) from the fixed origin, and odd trajectories are their reflections in the finitely many bounded contact vertices, so obey the same annular bounds. The chosen annuli can be disjoint. At sufficiently small common \(\varepsilon>0\), all branches persist and stay disjoint. This proves the stated divergence of the available number of orbits as the scale tends to zero, without a rate and without any claim for a fixed nonsmall size.
