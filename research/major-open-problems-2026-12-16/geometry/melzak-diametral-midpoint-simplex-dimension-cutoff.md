# Melzak’s diametral-midpoint simplex exists exactly in dimension two

**Problem and result.** [Melzak (1968), Problem 7, p.491](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/ABE7BF78E2169F29B11ADF3B225DD157/S0008439500056733a.pdf/div-class-title-more-problems-connected-with-convexity-div.pdf#page=3) asks whether every body \(K\subset\mathbb R^d\), \(d\ge2\), of constant width 1 has a simplex \(T\) with \(M(K)\subset T\subset\operatorname{int}K\), where \(M(K)\) consists of the midpoints of its length-one chords. The second clause of [Croft–Falconer–Guy A27, p.38](https://dokumen.pub/unsolved-problems-in-geometry-unsolved-problems-in-intuitive-mathematics-1nbsped-9781461269625-9781461209638.html) relaxes the last inclusion to \(T\subset K\). The strict inclusion is always possible in dimension two; in **every** dimension \(d\ge3\) even the relaxed inclusion fails, including for real-analytic positively curved bodies. Thus the stronger simplex scheme fails as early as three dimensions, independently of the known high-dimensional Borsuk counterexamples and despite the planar and three-dimensional positive Borsuk theorems.

**Priority scope.** Melzak's different [1965 Problem 19, p.568](https://doi.org/10.4153/CMB-1965-040-x), also printed as A27's first clause, asks for the maximum diameter of \(M(K)\); its sharp values \(1/2\) in the plane and \(1/\sqrt2\) in higher dimensions were proved in the more general length-threshold theorem of [Dutkevich (1969)](https://www.mathnet.ru/eng/mzm6927), with [1970 erratum](https://www.mathnet.ru/eng/mzm9634), and are not claimed here. The 2019 [constant-width monograph, §7.5, p.161](https://dokumen.pub/bodies-of-constant-width-an-introduction-to-convex-geometry-with-applications-1st-ed-978-3-030-03866-3-978-3-030-03868-7.html) repeats the simplex question and the Borsuk implication. The implication already rules out the simplex scheme wherever Borsuk is false. The dimension-three obstruction, all-dimensional cutoff and strict planar theorem below are independent of that implication. No exact prior for these conclusions was located in targeted searches.

## 1. Dimension two: a triangle in the interior

Choose a smallest circumdisk \(RB\) of \(K\) centered at zero. A constant-width-one body has diameter one. If \(R=1/2\), comparison of the two support functions in opposite directions forces \(K=RB\); the midpoint set is \(\{0\}\). Otherwise, three circumcontacts \(a,b,c\) form a triangle \(S\) with zero in its interior: zero belongs to the convex hull of the circumcontacts of a minimum disk, and there is no antipodal contact pair because \(2R>1\). Use planar Carathéodory, noting that zero on the boundary of the chosen triangle would force such a pair.

For any diameter endpoints \(x,y\), their midpoint \(m\) satisfies
\[
|m|^2=(|x|^2+|y|^2)/2-1/4\le R^2-1/4.
\tag{1}
\]
The distance of zero from each side line of \(S\) is \(\sqrt{R^2-\ell^2/4}\), where \(\ell\le1\) is its side length. Thus \(M(K)\subset\sqrt{R^2-1/4}B\subset S\). A side can meet \(M(K)\) only if its length is one, and then only at its own midpoint, the unique contact of its line with that disk.

We can move all vertices of \(S\) slightly into \(\operatorname{int}K\), retaining the containment, if zero, one, or two sides have length one. In the zero case use a small shrink. In the other cases assign to each unit side a vertex not belonging to another unit side; if there are two, these are the two non-shared endpoints. At its assigned vertex choose a velocity pointing toward an interior point of \(K\) whose projection on the outward side normal is strictly bigger than the vertex's projection. Such points exist: that side line cannot support \(K\), since it passes through two different points of the strictly convex body. Move all other vertices with arbitrarily small velocities toward zero. For each unit side the average outward normal velocity of its two vertices is then strictly positive. If \(n_e(t)\) is the moving outward normal and \(m_e(t)\) the moving midpoint, the derivative of \(n_e(t)\cdot(x-m_e(t))\) at \(t=0,x=m_e(0)\) is minus that average and is strictly negative. It stays negative in a fixed neighborhood of \(m_e(0)\) and for small time. On the rest of the compact \(M(K)\) that side inequality has a uniformly strict gap at time zero. This works simultaneously for all three sides; the perturbed vertices lie in the interior and so does their triangle.

If all three sides have length one, \(K\) is the unit Reuleaux triangle with these vertices: it is contained in their three unit disks, whose intersection itself has width one, so the support identities force equality. Every unit chord has a vertex endpoint \(v_i\); at a smooth point on the circular arc centered at \(v_i\) its sole unit-distance partner in \(K\) is \(v_i\), by the supporting-normal condition. Write that chord's other endpoint \(y\) by its angle \(\phi\in[0,\pi/3]\) from the \(v_iv_j\) ray toward \(v_iv_k\). Its barycentric coordinates opposite \(v_i\) are \(\lambda_j=\sin(\pi/3-\phi)/\sin(\pi/3)\) and \(\lambda_k=\sin\phi/\sin(\pi/3)\), both in \([0,1]\), with sum at least one by the triangle inequality for the unit-edge expansion of \(y-v_i\). Therefore all barycentric coordinates of \((v_i+y)/2\) lie in \([0,1/2]\), which describes the medial triangle. The medial triangle's vertices are strict segment midpoints, hence interior to the strictly convex \(K\). This completes the strict planar case.

## 2. The regular simplex forces the only possible enclosing simplex

Let \(S=\operatorname{conv}\{v_0,\ldots,v_d\}\) be a unit-edge regular simplex centered at zero, with circumradius \(R=\sqrt{d/(2(d+1))}\), so \(v_i\cdot v_j=-R^2/d\) for \(i\ne j\). Any diameter-one set \(K\) containing \(S\) lies in \(RB\) and meets its sphere only in the vertices of \(S\): if \(z\in K\) has \(|z|\ge R\), then
\[
v_i\cdot z\ \ge\ (|z|^2+R^2-1)/2\ \ge\ -R^2/d
\]
for all \(i\), putting \(z\) in \(S\) by its facet inequalities. The only points of \(S\) of norm at least \(R\) are its vertices.

For \(d\ge3\), the convex hull of the edge midpoints of \(S\) contains \((R/d)B\). Indeed that convex hull is exactly the part of \(S\) where each barycentric coordinate is at most \(1/2\) (the vertices of the chopped barycentric simplex have exactly two coordinates \(1/2\)). On \((R/d)B\), each barycentric coordinate \((1+d\,v_i\cdot z/R^2)/(d+1)\) lies in \([0,2/(d+1)]\).

Consequently any simplex \(T\) with \(M(K)\subset T\subset K\) must have all its vertices on the sphere \(R\partial B\). To see this directly, let \(p_i\) be its vertices, \(n_i\) its outward unit facet normals opposite \(p_i\), \(\alpha_i>0\) its facet-area shares, and \(h_i\ge R/d\) the facet heights from zero because \((R/d)B\subset T\). The identity \(\sum_i\alpha_i n_i=0\) gives
\[
-\sum_i\alpha_i n_i\cdot p_i
=\sum_i\sum_{j\ne i}\alpha_j h_j\ge R.
\]
The left side is at most \(R\) since \(|p_i|\le R\); all terms must be saturated, so \(|p_i|=R\) for all \(i\). Since \(K\cap R\partial B\) contains only the \(v_i\), the only candidate \(T\) is \(S\).

## 3. Add one diametral midpoint beyond a facet

In the sum-zero hyperplane in \(\mathbb R^{d+1}\), take \(v_i=(e_i-\mathbf1/(d+1))/\sqrt2\). Let \(F\) be the facet opposite \(v_0\). Put
\[
w=\frac1d\sum_{k=1}^d v_k-\frac{v_1+v_2}{2},
\qquad
w'=w-\varepsilon v_0,
\]
where \(\varepsilon>0\) is small. We have \(w\perp v_2-v_1\), \(w\perp v_0\), and
\[
v_2\cdot w=(v_2-v_0)\cdot w=\frac1{2d}-\frac14<0,\qquad
(v_2-v_j)\cdot w=-\frac14\quad(3\le j\le d).
\]
The strict signs persist for \(w'\), which is still orthogonal to \(v_2-v_1\) but points strictly outside the facet \(F\) since \(v_0\cdot w'<0\). For a sufficiently small \(t>0\) set
\[
y=v_1+\frac{v_2-v_1+t w'}{\sqrt{1+t^2|w'|^2}}.
\]
Then \(|y-v_1|=1\), while \(|y-v_i|<1\) for \(i\ne1\) by the displayed derivatives (and proximity to \(v_2\) for \(i=2\)). Also \(y\) is strictly on the outside of \(F\), hence \((v_1+y)/2\notin S\). The finite set \(\{v_0,\ldots,v_d,y\}\) thus has diameter one. Complete it to a width-one body \(K\) by the classical Euclidean diameter completion theorem (a maximal extension of the same diameter is complete, and Euclidean completeness is equivalent to constant width). Section 2 leaves only \(S\) as the candidate simplex, but the chord \([v_1,y]\) excludes it.

## 4. Analytic positive curvature

For a body of constant width one, for each \(u\) the support points \(x_K(u)\) and \(x_K(-u)\) are unique and differ by \(u\): any pair of extreme points in the two supporting planes has \(u\)-projection difference one and distance at most one, forcing the same pair and exactly that difference. In particular the body is strictly convex. Thus \(M(K)\) is the image of the sphere under \(u\mapsto[x_K(u)+x_K(-u)]/2\). If \(K_j\to K\) in Hausdorff distance within the width-one class, the support points converge uniformly in \(u\) by compactness and their uniqueness at every limiting normal. Hence \(M(K_j)\to M(K)\) in Hausdorff distance. If each \(K_j\) had an intermediate simplex, pass to convergent subsequences of its \(d+1\) vertices. The limiting convex hull would contain \(M(K)\) and lie in \(K\); it is full-dimensional since \(M(K)\) contains the edge midpoints used in §2. This contradicts §3.

Finally, analytic positive-curvature width-one support functions are dense in the width-one class. Average rotated copies of the support function with the normalized density \(c_N e^{N\operatorname{tr}Q}\) on \(SO(d)\). The density concentrates at the identity, giving uniform approximation. The average is analytic in the direction variable: in a local analytic choice \(u=Q_u u_0\), change variables to place \(Q_u^{-1}\) in the analytic density, so derivatives and holomorphic extension are uniform on a small complex coordinate neighborhood over the compact group. The averaged function is still a support function, still with opposite sum one, and its spherical radius matrix \(\nabla^2 h+hI\) is positive semidefinite. Mix in an arbitrarily small positive fraction of the support function \(1/2\) of the radius-half ball, keeping width one and making that matrix positive definite. The usual support parametrization then gives the asserted real-analytic positively curved counterexamples by the preceding openness argument.
