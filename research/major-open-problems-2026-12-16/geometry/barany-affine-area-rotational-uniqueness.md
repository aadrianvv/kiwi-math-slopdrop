# Uniqueness of the inscribed affine-area maximizer for three-dimensional bodies of revolution

**Theorem.** Let \(K\subset\mathbb R^3\) be a convex body with \(C^2\) boundary and positive principal curvatures, invariant under all rotations about a fixed axis. Then exactly one convex body \(L_*\subset K\) maximizes the classical affine surface area among **all** convex bodies contained in \(K\). Its axis and rotations include the stated axis and rotations of \(K\). The assertion also holds for affine images of such \(K\), since classical affine surface area transforms by a positive determinant factor.

This proves a three-dimensional symmetry class of Bárány's uniqueness conjecture, [Böröczky, *Random polytopes and the affine surface area*, Conjecture 9, p. 130](https://real.mtak.hu/86263/1/barany70kotet_VEGLEGES.pdf#page=130). It is not a result about the distribution of general lattice polytopes. The prior elliptic-type theorem of [Schneider (2012), Theorems 1–2](https://home.mathematik.uni-freiburg.de/rschnei/Aff.surf.ell.type.pdf) applies where \(f_K^{-1/4}\) is itself a support function, with \(f_K\) the curvature density; §5 below gives a smooth rotational example outside that class. We use the three-dimensional enclosed-obstacle regularity of [Sheng–Trudinger–Wang (2006)](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf), not a general affine surface-area concavity assertion. Targeted searches found no previous uniqueness theorem for this rotational class.

In the smooth strongly convex setting, [Sasaki (1984), §2 and the discussion on p. 32](https://www.sci.kumamoto-u.ac.jp/~kjm/BKS/kjmpdf/KJSM/v16-3-sasaki.pdf#page=10) already derives affine midpoint geometry from equality under Steiner symmetrization. Here we need that mechanism for obstacle maximizers with only the stated global regularity and use it to settle rotational-container uniqueness.

## 1. Regularity and equality in vertical symmetrization

Write \(\Omega(L)\) for affine surface area. The upper semicontinuity of \(\Omega\) and compactness give a maximizer, of positive area since \(K\) contains a ball; the affine isoperimetric inequality excludes a lower-dimensional maximizer. The enclosed-obstacle problem of Sheng–Trudinger–Wang is exactly this problem for \(U=\operatorname{int}K\): passing from bodies strictly inside \(U\) to those in \(\overline U\) leaves the supremum unchanged by inward homothety, and their maximizer and contact set are taken in this closure. Their Theorem 1.1 gives \(C^{1,1}\) boundary here, Corollary 4.3 gives strict convexity, and Proposition 2.1 gives smooth locally positive curvature at each noncontact point (the free surface is locally affine maximal by their §1).

At a contact point where a \(C^{1,1}\) graph of \(\partial L\) has a second-order expansion, the coinciding tangent plane is also the tangent plane of \(K\), by containment and uniqueness of the two normals. In coordinates writing both as lower graphs, the graph of \(L\) lies above the graph of \(K\) with equality at contact. Consequently its Hessian is bounded below by that of \(K\), and is positive definite. It follows that each maximizer has positive second fundamental form almost everywhere on its boundary.

Move the axis to the vertical axis \(t\), and write points as \((x,t)\in\mathbb R^2\times\mathbb R\). Let \(e\) be a horizontal unit direction, \(H=e^\perp\) its orthogonal plane containing the axis, and \(D\) the projection of a maximizing \(L\) onto \(H\). The fibers over \(p\in D\) are intervals \([-b(p),a(p)]\) along \(e\), where \(a,b\) are concave. On \(\operatorname{int}D\) there is nonzero fiber length and both graphs are locally \(C^{1,1}\): at an endpoint of an interior-projection fiber the normal cannot lie in \(H\), which would support the projection at \(p\). Their negative Hessians are positive definite almost everywhere by the preceding regularity.

The Steiner symmetral obtained by replacing each interval with the centered interval of radius \((a+b)/2\) stays in \(K\), since the fibers of \(K\) in this direction are centered intervals. By the affine area graph formula of Sheng–Trudinger–Wang (1.2), the contribution of each graph equals the integral of \(\det(-D^2 a)^{1/4}\) or \(\det(-D^2 b)^{1/4}\). Other points of \(L\) above \(\partial D\) have normals in an equator; the area formula for its Lipschitz Gauss map gives zero integral of Gaussian curvature on this set, hence no affine area contribution. For the symmetral its two graph contributions are a lower bound on its total area. Concavity of \(\det^{1/4}\) on \(2\times2\) positive semidefinite matrices now gives a nondecrease. On positive definite matrices equality is strict unless the two matrices coincide: use Minkowski's determinant inequality for \(\det^{1/2}\), followed by the strictly concave square root. Maximality therefore gives \(D^2(a-b)=0\) almost everywhere on \(\operatorname{int}D\). The local \(C^{1,1}\) regularity implies that its distributional Hessian is zero there, so the fiber midpoint \(\ell_e=(a-b)/2\) is affine. The conclusion extends to the whole closed projection by continuity; at its boundary strict convexity makes the fiber a singleton, and limits of its two endpoints agree.

Thus \(L\) is invariant under the affine reflection of each \(e\)-parallel fiber through \(y=\ell_e(p)\), for every horizontal direction \(e\). This need not initially be an orthogonal reflection.

## 2. All maximizers straighten to rotational maximizers

Fix any \(t\) in the interior of the axial projection interval of \(L\), and let \(c(t)\) be the centroid of its horizontal section \(L_t\). The affine reflections in §1, restricted to this plane, have linear parts \(S_e\) independent of \(t\). Each \(S_e\) is an involution with negative eigenline \(\mathbb R e\), fixes a complementary line, and has determinant \(-1\). These reflections preserve the section, hence fix its centroid.

At one interior height \(t_0\), let \(\Sigma\) be the positive definite covariance matrix of the uniform measure on \(L_{t_0}\). Invariance shows \(S_e\Sigma S_e^{\mathsf T}=\Sigma\). Choose \(B\) to be a positive scalar multiple of \(\Sigma^{-1/2}\) with \(\det B=1\). Then \(B S_e B^{-1}\) is an orthogonal reflection with negative eigenline \(\mathbb R B e\). Since these lines exhaust all lines, \(B(L_t-c(t))\) is invariant under every orthogonal reflection about the origin for every interior \(t\); it is a disk of radius \(r(t)>0\).

Moreover \(c(t)\) is affine in \(t\). Indeed, the centroid fixed-point relation for the \(e\)-reflection has form \(S_e c(t)+p_e t+q_e=c(t)\). After multiplication by \(B\) and taking scalar product with \(Be\), it becomes
\[
 2(Be)\cdot Bc(t)=(Be)\cdot B(p_e t+q_e).
\]
Two linearly independent horizontal directions give two independent linear functionals, proving the claim. Extend this centroid path to the endpoints of the interval; the limiting sections are singletons by strict convexity.

The determinant-one affine map \((x,t)\mapsto(B(x-c(t)),t)\) turns \(L\) into a rotational body \(R_L\) of the same affine area. This body fits in \(K\): at each height the disk has area equal to that of \(L_t\); since \(K_t\) is a centered disk containing \(L_t\), its radius is at least \(r(t)\). Thus every maximizer yields a rotational maximizer.

## 3. A unique rotational maximizer

A strictly convex rotation body has disk radius profile \(r(t)>0\) on the interior of an interval of positive length \(a\), and \(r=0\) at its two axial endpoints. The profile is concave and locally \(C^{1,1}\) away from those endpoints: away from the poles its meridian is a \(C^{1,1}\) graph over \(t\), since a normal parallel to the axis occurs only at the poles. For \(v(s)=r(p+as)\), \(0\le s\le1\), where \(p\) is the lower endpoint, the curvature formula at almost every point gives
\[
 \Omega(R)=2\pi\int r(t)^{3/4}(-r''(t))^{1/4}\,dt
           =2\pi a^{1/2}\int_0^1 v(s)^{3/4}(-v''(s))^{1/4}\,ds.             \tag{1}
\]
In fact the surface-area element after integration over the circle is \(2\pi r\sqrt{1+r'^2}\,dt\); the Gaussian curvature is
\((-r'')/[r(1+r'^2)^2]\), and the factors in \(1+r'^2\) cancel in its fourth root.

Let two rotational maximizers have profiles \(v_i\) and axial intervals \([p_i,p_i+a_i]\). For \(0<\theta<1\), interpolate the intervals and the normalized profiles:
\[
 p_\theta=(1-\theta)p_1+\theta p_2,\quad
 a_\theta=(1-\theta)a_1+\theta a_2,\quad
 v_\theta=(1-\theta)v_1+\theta v_2 .
\]
The resulting body fits in \(K\): its boundary circle at each normalized \(s\) is formed by combining the two original boundary circles pointwise at the same angle, and its interior disks then fit by convexity. The weighted geometric mean \((x,y)\mapsto x^{3/4}y^{1/4}\) is concave on the nonnegative quadrant, so writing \(M\) for the common maximum,
\[
 \Omega(R_\theta)\ \ge\
 M\, a_\theta^{1/2}\bigl((1-\theta)a_1^{-1/2}+\theta a_2^{-1/2}\bigr).
\]
Strict convexity of \(a^{-1/2}\) forces \(a_1=a_2\). Now equality in the weighted geometric mean, with \(v_i>0\) and \(-v_i''>0\) almost everywhere on the interior, gives
\[
 v_1''(s)/v_1(s)=v_2''(s)/v_2(s)\quad\text{a.e. on }(0,1).
\]
The Wronskian \(W=v_1'v_2-v_1v_2'\) is locally absolutely continuous and constant.

At the lower pole of each original body \(v_i(s)\le C_i\sqrt{s}\) for small \(s\). If the pole is free, the smooth positive-curvature local graph yields this from a positive quadratic lower bound for its axial height as a function of radius. If the pole touches \(K\), it is the lower pole of \(K\) itself (the container axis is interior at all intermediate heights); the same quadratic bound for \(K\) gives the claim by containment. Thus \(\int_0^{1/2} v_i^{-2}=\infty\). If \(W>0\) then \((v_1/v_2)'=W/v_2^2\) would make the ratio negative sufficiently near zero, and if \(W<0\) the same reasoning applies to the reciprocal ratio. Hence \(W=0\), the profiles are proportional, and equal positive affine areas in (1) at equal \(a\) make them identical.

If the two bodies were distinct axial translates, their convex hull would still fit in \(K\). It has the same profile on the left and right of its widest section, with a flat interval of maximal radius added between those two parts. Indeed the convex hull is the Minkowski sum of one body with the segment between the translates, and the new radius at height \(t\) is the maximum of the original concave radius on the corresponding interval of allowed heights. The inserted cylinder has Gaussian curvature zero, so (1) gives the same affine area. This contradicts strict convexity of any maximizer, completing the uniqueness of the rotational maximum \(R\).

## 4. The straightening cannot conceal another maximizer

For an arbitrary maximizer \(L\), its straightening in §2 must be \(R\). Thus sections are \(c(t)+A(r(t)B^2)\) with fixed \(\det A=1\) and affine \(c(t)\). Let \(R_K(t)\) be the container radius. Since \(R\) is maximal,
\[
 \inf_{\{t:r(t)>0\}}\frac{R_K(t)}{r(t)}=1.
\]
Otherwise an expansion by a factor \(>1\) in the horizontal plane, fixing the axis, would still fit and would strictly increase affine area by affine covariance. The width bound of each contained section gives \(\|A\|\,r(t)\le R_K(t)\), independently of \(c(t)\). Taking the infimum shows \(\|A\|\le1\); since \(\det A=1\), both singular values are 1. Now the sections of \(L\) are disks with
\[
 |c(t)|\le R_K(t)-r(t).
\]

If an interior height \(t_0\) satisfies \(R_K(t_0)=r(t_0)>0\), the differentiable nonnegative difference \(R_K-r\) has derivative zero there. The affine function \(c(t)\) vanishes at \(t_0\) and is bounded by \(o(|t-t_0|)\), hence vanishes identically.

If no such height exists, any contact of \(R\) with \(K\) occurs at an axial pole. Maximality forces both poles to be in contact: if none is in contact one can enlarge \(R\) slightly, and if just one pole is in contact its only active unit support normal is the outward normal of \(K\) there, since \(K\) is smooth. A sufficiently small translation in the direction opposite to this normal puts \(R\) strictly inside \(K\). To justify the translation, near the sole active normal the translated support decreases strictly, and away from a neighborhood of it the original support gap has positive minimum. A subsequent small enlargement is again impossible at an optimum. At both contacting poles the corresponding sections of \(K\) are singleton axis points, so the affine function \(c\) vanishes at both ends and identically. Thus \(L=R\).

## 5. The class is not covered by the elliptic-type theorem

For an example take the rotational support function \(h(u)=1+\tfrac14(u\cdot e_3)^4\). Write \(z=u\cdot e_3\) and more generally \(h(z)=1+\gamma z^4\). The circumferential and meridional curvature radii of this support function are
\[
 1-3\gamma z^4,\qquad 1+12\gamma z^2-15\gamma z^4,
\]
obtained from \(h-z h'\) and \(h-z h'+(1-z^2)h''\), respectively. Both are \(\ge1/4\) for \(\gamma=1/4\), so the support defines a \(C^\infty\) positively curved rotation body. The curvature density \(f\) is their product, and \(f^{-1/4}=1-3\gamma z^2+O(z^4)\). Its meridional support radius at the equator is \(1-6\gamma=-1/2\); it cannot be a support function. This is strictly outside Schneider's prior elliptic-type condition, without asserting that every such example's maximizer is smaller than its container.
