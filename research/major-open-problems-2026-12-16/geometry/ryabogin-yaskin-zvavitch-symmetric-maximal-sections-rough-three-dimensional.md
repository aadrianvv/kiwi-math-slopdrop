# Centrally symmetric maximal sections force central symmetry in dimension three

**Theorem.** Let \(K\subset\mathbb R^3\) be a convex body. Suppose for each unit direction \(u\) at least one of its maximum-area sections perpendicular to \(u\) is centrally symmetric. Then \(K\) is centrally symmetric. No boundary regularity, uniqueness of maximizers, or continuity of the selection is assumed.

This is the dimension-three case of [Ryabogin–Yaskin–Zvavitch, §8, Question 17, p. 9](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=9) (2012 online / 2013 proceedings). Together with the three-point argument in the [companion manuscript](ryabogin-yaskin-zvavitch-congruent-maximal-sections-all-dimensions.md), it answers Question 17 in every dimension \(d\ge3\). In \(d=2\) the section assumption is automatic and cannot imply symmetry. [Makai–Martini–Ódor](https://doi.org/10.1112/S0025579300015680) prove symmetry when all directions have maximizing planes through one point. [Montejano’s shaken Rogers theorem](https://www.matem.unam.mx/~luis/pdfs/keldish.pdf#page=2), Theorem 1.2, assumes strict convexity and a continuous odd family in which every two selected sections meet in the interior (his definition of a “2-cycle of sections”); those hypotheses are not used here. The proof does not address the broader, nonmaximal Question 16 in dimension three.

## 1. Good directions, and a stationary section

For almost every \(u\), **every** plane perpendicular to \(u\) meets the singular part of \(\partial K\) in a set of zero length. Here is a justification of the simultaneous statement. Locally, \(\partial K\) is the graph of a locally Lipschitz convex or concave function of two variables in an inward transverse frame. Work on compact subcharts with subgradient bound \(L\) and take the convex sign. The nondifferentiability set is covered by the sets on which there are subgradients whose \(j\)-th coordinates bracket rational numbers \(a<b\), for \(j=1,2\). For two points \(x,y\) of such a set with \(y_j>x_j\), apply monotonicity of the subgradient to the larger choice at \(x\) and the smaller choice at \(y\). It gives \((b-a)(y_j-x_j)\le2L|y_{3-j}-x_{3-j}|\). Thus these sets lie on countably many Lipschitz curves, also after lifting to \(\partial K\). They can be parametrized by Lipschitz maps with nonzero derivative almost everywhere, since one of the planar coordinates is just the parameter. By Fubini, for almost every \(u\), the derivative of the height in direction \(u\) is nonzero at almost every parameter on every such curve. Every level set of each of these Lipschitz height functions has measure zero, since its derivative vanishes almost everywhere on that level set. Lipschitz images then have zero length. In addition exclude the at most countably many directions of the positive-area support faces. Call the remaining full-measure set of directions good.

Fix a good direction. Use coordinates \((x,z)\in\mathbb R^2\times\mathbb R\) with the chosen maximizing slice at \(z=0\) and its center at the origin. Its planar body \(B=-B\) has area \(A_0>0\). Its plane meets \(\operatorname{int}K\) by goodness, so its relative interior, in particular \(0\), lies in \(\operatorname{int}K\). At arclength-almost every \(w\in\partial B\), both \((w,0)\) and \((-w,0)\) are regular boundary points of \(K\). The normal at \((w,0)\) can be written \((\nu(w),q(w))\), where \(\nu(w)\) is a unit outer normal of \(B\). The horizontal component can be normalized and \(q\) is uniformly bounded: a unit normal of \(K\) at \((w,0)\) has scalar product with \((w,0)\) at least the radius of a fixed centered inner ball of \(K\).

For each \(\theta\in S^1\), write \(r_\theta(s)=\max\{r\ge0:(r\theta,s)\in K\}\) for small \(|s|\). It is concave in \(s\) by convexity, uniformly bounded, uniformly Lipschitz on a smaller interval, and bounded below there. Let \(B_s\) be the slice at height \(s\), projected horizontally, and \(A_s=|B_s|=\tfrac12\int r_\theta(s)^2\,d\theta\). At a regular point \(w=r_\theta(0)\theta\), differentiation of the boundary constraint gives
\[
 r_\theta'(0)=-q(w)/(\nu(w)\cdot\theta).
\]
Indeed the boundary at a regular point differs from its tangent plane by \(o\) of the displacement and the radial displacement is \(O(|s|)\). The normal factor is bounded away from zero by a centered inball of \(B\). Radial projection preserves arclength-null sets; polar coordinates give \(d\ell=r_\theta(0)d\theta/(\nu(w)\cdot\theta)\) almost everywhere. Dominated differentiation and height maximality yield
\[
 \int_{\partial B}q\,d\ell=0,\qquad
 \int_{\partial B}q_e\,d\ell=0,\qquad q_e(w)=\tfrac12(q(w)+q(-w)).
 \tag{1}
\]

## 2. A nonzero even normal slope makes the height strongly stable

Suppose \(q_e\) is not zero almost everywhere. We show that the selector displacement for a nearby tilt is \(O\) of the tilt, without assuming any initial differentiability of a selector.

Write \(b,b_s\) for the planar support functions of \(B,B_s\). At any regular point \(w\) with normal \((\nu,q)\), the supporting plane gives \(b_s(\nu)\le b(\nu)-qs\). Evaluating at the radial point \((r_{w/|w|}(s)w/|w|,s)\) gives the opposite inequality up to \(o(|s|)\) from tangency. Thus \(b_s(\nu)=b(\nu)-qs+o(|s|)\) on both sides. Take a regular antipodal pair on which \(q_e\ne0\); the paired normal at \(-w\) projects to \(-\nu\), so
\[
 (b_s-b)(\nu)+(b_s-b)(-\nu)=-2q_e(w)s+o(|s|).
 \tag{2}
\]

To convert this into an area loss, put
\[
 Q(f,g)=\tfrac12\int_{S^1}(fg-f'g')\,d\theta,\qquad V_s=Q(b,b_s).
\]
This is the mixed area form on support functions; the area formula holds for all planar convex bodies by smoothing their support functions with positive circular convolution and passing in \(H^1\). Convexity gives \((B+B_s)/2\subset B_{s/2}\), whose area is at most \(A_0\). The mixed area inequality gives \(V_s\ge\sqrt{A_0 A_s}\). Thus, writing \(\delta_s=A_0-A_s\ge0\), we have
\[
 A_0-\delta_s\le V_s\le A_0+\delta_s/2,\qquad
 -Q(g_s,g_s)=V_s^2/A_0-A_s\le C\delta_s,\qquad
 g_s=b_s-(V_s/A_0)b.
 \tag{3}
\]
If \(Q(g,b)=0\), then after dropping the first harmonics \(\ell\) of \(g\),
\[
 \|g-\ell\|_\infty^2\le C_B[-Q(g,g)].
 \tag{4}
\]
For completeness, write \(g=m_g+\ell+g_2\), with \(g_2\) of frequencies at least two, and use \(\|f_2\|_E^2=\tfrac12\int(f_2'^2-f_2^2)\). Orthogonality gives \(\pi m_g m_b=\langle g_2,b_2\rangle_E\); since \(\pi m_b^2-\|b_2\|_E^2=A_0>0\), it follows that \(-Q(g,g)\ge [A_0/(\pi m_b^2)]\|g_2\|_E^2\). This controls the mean and the \(H^1\) norm after dropping \(\ell\), proving (4) by the one-dimensional Sobolev embedding.

First harmonics cancel in the pair of evaluations (2). Equations (3)–(4) therefore give \(\delta_s\ge c s^2\) for all sufficiently small \(s\) of either sign. In particular \(0\) is the unique maximizer by Brunn–Minkowski, since \(A_s^{1/2}\) is concave. The secant bounds from this concavity imply
\[
 A_{s,-}'\le-c_1s\quad(s>0),\qquad A_{s,+}'\ge c_1|s|\quad(s<0)
 \tag{5}
\]
near zero; the minus and plus derivatives are from the left and right, respectively. The area rather than its square root satisfies these bounds since it is locally bounded away from zero.

For planes \(z=t-v\cdot x\), let \(R(v,t,\theta)\) be the radial endpoint of the horizontal projection about \(x=0\). Locally it solves \(R=r_\theta(z)\), \(z=t-(v\cdot\theta)R\), because \(z\mapsto z+(v\cdot\theta)r_\theta(z)\) is strictly increasing with inverse uniformly Lipschitz when \(v\) is small. One-sided derivatives obey the exact identity
\[
 \partial_{t,\pm}R=\frac{r_{\theta,\pm}'(z)}{1+(v\cdot\theta)r_{\theta,\pm}'(z)}.
\]
We have \(t-C_0|v|\le z\le t+C_0|v|\), with \(C_0\) chosen above the uniform radial bound. Monotonicity of the derivatives of the concave \(r_\theta\), the displayed denominator estimate, and
\(\big|R-r_\theta(t\pm C_0|v|)\big|\le C|v|\) give, after multiplication by \(R\) and integration, the bounds
\[
 A'_{t+C_0|v|,\pm}-C_2|v|\ \le\ 
 \partial_{t,\pm}\bigl[\tfrac12\int R(v,t,\theta)^2\,d\theta\bigr]\ \le\
 A'_{t-C_0|v|,\pm}+C_2|v|.
 \tag{6}
\]
The bounded derivatives allow dominated one-sided differentiation, and the factor between horizontal area and actual plane area is the constant \(\sqrt{1+|v|^2}\), irrelevant to stationarity. Every selected maximizing height tends to zero as \(v\to0\): Hausdorff limits, after aligning the planes, give the upper area bound at any limiting height, and the area at \(t=0\) converges to \(A_0\) by the radial representation, so uniqueness forces the limit. At the selected height the left derivative is nonnegative and the right derivative nonpositive. Apply (6) on the appropriate side with (5) to obtain \(|t(v)|\le C_3|v|\).

## 3. Antipodal first variations with no differentiable selection

Still assuming that \(q_e\) is nonzero on positive arclength, let \(c(v)\) be the horizontal center of a chosen centrally symmetric maximizing slice at its height \(t(v)\). All the projected radial functions about \(0\) differ from \(r_\theta(0)\) by \(O(|v|)\), by the preceding bounds. The projected centroid formula, using \(\int R^3\theta/3\) divided by area, gives \(c(v)=O(|v|)\). After recentering, their radial functions still differ uniformly by \(O(|v|)\): Hausdorff distance \(O(|v|)\) between bodies with a fixed centered inball gives the two inclusions between dilates \(1\pm O(|v|)\) by support comparison.

Along \(v=\varepsilon e_i\) for the two coordinate vectors, pass to subsequences so \(c(v)/\varepsilon\to C e_i\) and \(t(v)/\varepsilon\to p\cdot e_i\), for some matrix \(C\) and vector \(p\). For any regular antipodal pair \(w,-w\) the two points in the perturbed section on the same recentered radial lines have horizontal displacements \(c(v)+a_\varepsilon w/|w|\) and \(c(v)-a_\varepsilon w/|w|\) from \(w,-w\), respectively. The same \(a_\varepsilon=O(\varepsilon)\) is used by central symmetry. Their vertical displacements are \(t(v)-\varepsilon e_i\cdot w+O(\varepsilon^2)\) and \(t(v)+\varepsilon e_i\cdot w+O(\varepsilon^2)\). Tangency at the two original points, subtraction to cancel the radial term, and division by \(2\varepsilon\) give
\[
 C^{\mathsf T}\nu(w)=q_e(w)w-q_o(w)p,\qquad
 q_o(w)=\tfrac12(q(w)-q(-w))
 \tag{7}
\]
for arclength-almost every \(w\). This uses only the two pointwise subsequential quotients and no differentiability of \(u\mapsto t(u)\).

We show (7) forces \(q_e=0\) almost everywhere. If \(p=0\) and \(C\) is singular, a proper line contains at most two points of \(\partial B\) on rays from its center, so (7) gives the conclusion at once. If \(p=0\) and \(C\) is invertible, then
\(\nu(w)\cdot w=q_e(w) w\cdot C^{-\mathsf T}w\). The left side is uniformly positive and \(q_e\) bounded. The continuous quadratic expression on the right, excluding \(q_e\), is bounded away from zero on a dense subset of the boundary and hence on all of it. It has constant sign, so \(q_e\) has constant strict sign almost everywhere, contrary to (1).

If \(p\ne0\), take a unit vector \(e\perp p\), and set \(a=Ce\). Equation (7) reads \(a\cdot\nu(w)=q_e(w)e\cdot w\). If \(a=0\) the conclusion is immediate. Otherwise the line \(e\cdot w=0\) meets \(\partial B\) at two antipodal points. Both of the one-sided limits of the planar normal at either point are orthogonal to \(a\) by boundedness of \(q_e\) and the last identity. These limits agree since both have strictly positive scalar product with that boundary point. Thus the normals at these two points are unique and opposite. On each connecting arc the normal turns monotonically within the corresponding closed semicircle between those normals, so \(a\cdot\nu\) has fixed weak sign. On the other arc both \(a\cdot\nu\) and \(e\cdot w\) change sign by central symmetry. The ratio \(q_e\) therefore has one fixed weak sign almost everywhere; (1) makes it zero almost everywhere. This contradicts the starting assumption in every case.

## 4. Difference-body sections and a common center

We now know, in each good direction \(u\), that for almost every \(w\in\partial B\) the normals of \(K\) at the antipodes \(c_u+w,c_u-w\) of its chosen maximizing section are opposite. Here \(c_u\) denotes the full three-dimensional section center. Passing to a subsequence of unit supporting normals along regular pairs proves that each antipodal boundary pair has at least one pair of opposite supporting normals, even at singularities. Write \(D=K-K\). If \(n\) is a unit supporting normal at \(c_u+w\) and \(-n\) supports at \(c_u-w\), then
\[
 2w\cdot n=h_K(n)+h_K(-n)=h_D(n).
\]
Consequently each \(2w\) is on \(\partial D\). Since \(0\) is interior to \(D\) and to \(2B\) in the plane, radial uniqueness and the inclusion \(2B\subset D\cap u^\perp\) yield \(2B=D\cap u^\perp\).

This centered shape fits in \(K\) in every direction: for a sequence \(u_j\to u\) of good directions, pass to a limit \(c_{u_j}\to c_u\) in \(K\) and use Hausdorff continuity of the central sections of \(D\), which follows by approximating boundary points by points in the interior of \(D\) and projecting these to nearby planes. We obtain
\[
 c_u+\tfrac12(D\cap u^\perp)\subset K.                         \tag{8}
\]
The final argument needs only this inclusion, not that the limiting translated section is itself maximizing.

For almost every \(n\in S^2\) the two support points \(x(n),x(-n)\) of \(K\) are unique, by differentiability almost everywhere of the support function. Their difference \(d_n=x(n)-x(-n)\ne0\) is the furthest point of \(D\) on its ray, since it is exposed by \(n\) with positive supporting value. This longest chord of \(K\) in that direction is unique as a segment: any pair with the same oriented displacement \(d_n\) must attain the two opposite support values along \(n\), and the points attaining them are unique. For any two such \(n,m\), take a unit vector \(u\) perpendicular to both \(d_n,d_m\). From (8), the pair \(c_u\pm d_n/2\) lies in \(K\), so chord uniqueness gives \(c_u=(x(n)+x(-n))/2\), and the same holds for \(m\). All these midpoints are therefore a single point \(c\). It follows that \(h_K(n)-h_K(-n)=2c\cdot n\) on a full-measure set, hence on the entire sphere by continuity. Equivalently \(K-c=-(K-c)\), as claimed. ∎