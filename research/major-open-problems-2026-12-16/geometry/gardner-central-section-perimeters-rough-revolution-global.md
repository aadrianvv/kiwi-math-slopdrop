# Global recovery of rough convex bodies of revolution from central-section surface areas

**Research draft, 19 December 2026.** [Gardner, *Geometric Tomography*, Problem 7.6, p. 289 (second edition), and his update, p. 10](https://faculty.gardner.wwu.edu/Update%20Version%202_0.pdf#page=10) ask for recovery of centered convex bodies in \(\mathbb R^3\) from central planar perimeters. [Ryabogin–Yaskin's survey, §3, Question 1](https://www.math.kent.edu/~ryabogin/RYZ.pdf#page=6) explicitly generalizes the question to any section dimension and any intrinsic volume. Gardner and the survey credit Howard–Nazarov–Ryabogin–Zvavitch's unpublished preprint for the \(C^1\) star-body-of-revolution scope in \(\mathbb R^3\); [Yaskin (2010), Introduction](https://www.math.ualberta.ca/~vladyaskin/papers/Perimeters.pdf#page=1) in particular records its ball-comparison implication and proves the all-dimensional origin-symmetric polytope case. [Rusu's thesis](https://people.math.sc.edu/howard/Theses/rusu.pdf) gives infinitesimal rigidity, and [Ryabogin–Yaskin, Theorem 2.4](https://www.math.kent.edu/~ryabogin/RYversion4.pdf) show that origin symmetry cannot be dropped. The result below gives global uniqueness for **convex bodies of revolution without regularity, in all ambient and section dimensions**, with no assumed common axis. The nonsymmetric, non-rotational, and arbitrary intermediate-intrinsic-volume problems are not included.

**Theorem.** Fix \(n\ge3\) and \(2\le m<n\). Let \(K_1,K_2\subset\mathbb R^n\) be full-dimensional origin-symmetric convex bodies of revolution, each about some axis through zero. If for every central \(m\)-plane \(E\) the \((m-1)\)-dimensional boundary areas of \(K_1\cap E\) and \(K_2\cap E\) agree, then \(K_1=K_2\). In particular constant data in any one such section dimension force an origin-symmetric convex body of revolution to be a Euclidean ball. All boundary areas are computed within the section plane.

## 1. The scalar data and axial monotonicity

For a fixed axis with unit direction \(e\), write the even radial profile as \(\rho(t)\), \(t=u\cdot e\), \(-1\le t\le1\); \(\rho>0\) and it is Lipschitz in \(t\) on compact subintervals of \((-1,1)\), since the radial function of an interior-centered convex body is Lipschitz on the sphere. Let \(b=|\operatorname{proj}_E e|\). On the unit sphere of \(E\), the section's radius is \(\rho(bv)\), where \(v\) is the coordinate along the projected unit axis. Every \(b\in[0,1]\) occurs, since \(m<n\). The radial area formula for a Lipschitz section says that the measured area is
\[
 2|S^{m-2}|\int_0^1 \rho(bv)^{m-2}
 \sqrt{\rho(bv)^2+b^2(1-v^2)\rho'(bv)^2}\,(1-v^2)^{(m-3)/2}\,dv.
\]
It follows from the area Jacobian of the injective radial boundary map and the spherical-coordinate area formula; the convention \(|S^0|=2\) includes \(m=2\). Put \(x=b^2\), \(y=b^2v^2\), \(r=(m-1)/2\), \(f(y)=\rho(\sqrt y)\), and
\[
 a(y)=y^{-1/2}f(y)^{m-1},\qquad \gamma(y)=4y(f'(y)/f(y))^2.
\]
Multiplying the data by \(x^{(m-2)/2}/|S^{m-2}|\) for \(x>0\) gives the function
\[
 I(x)=\int_0^x(x-y)^{r-1}a(y)\sqrt{1+\gamma(y)(x-y)}\,dy. \tag{1}
\]
On every compact \(y\)-interval in \([0,1)\), \(a(y)=O(y^{-1/2})\), \(\gamma(y)=O(1)\), and \(a\) is locally absolutely continuous away from zero.

To record the needed positivity, let \(R(z)\) be the horizontal radius at height \(z\) in the upper half of the body and \(h>0\) the top height. The profile \(R\) is even and concave on \([-h,h]\), positive and locally Lipschitz on \((-h,h)\), and nonincreasing for \(z\ge0\). Set \(t_* =h/\sqrt{h^2+R(h)^2}\), so \(t_*=1\) when the top face is a point. Before the top face,
\[
 t=t(z)=\frac{z}{\sqrt{z^2+R(z)^2}},\qquad z=t\rho(t).
\]
The ray through a side-boundary point with \(z<h\) is a radial boundary ray (zero is interior). This continuous map is strictly increasing on \([0,h)\), onto \([0,t_*)\); its inverse is the displayed axial height. On compact \(z\)-intervals below \(h\) its derivative
\[
 t'(z)=\frac{R(z)^2-zR(z)R'(z)}{(z^2+R(z)^2)^{3/2}}
\]
is bounded above and bounded below by a positive constant, almost everywhere. Consequently \(d(t\rho(t))/dt\) is bounded below by a positive constant on every \([0,T]\) with \(T<t_*\), in the a.e. sense. Equivalently, on the corresponding \(y\)-interval,
\[
 1+2y f'(y)/f(y)\ \ge\ c>0. \tag{2}
\]
After \(t_*\), the radial boundary point lies in the flat top face and \(\rho(t)=h/t\). Convexity, compactness and concavity give \(R(h)=\lim_{z\uparrow h}R(z)\), so the profiles meet at the threshold. No differentiability at the equator, at cap edges, or along the side was assumed.

## 2. Inverting locally below the first cap

For two coaxial bodies with equal data, fix \(0<X<\min(t_{*,1}^2,t_{*,2}^2)\). All the above bounds, including (2), hold on \((0,X]\) for both bodies. We prove equality progressively on subintervals \([x_0,x_0+\ell]\subset[0,X]\), starting at zero. Once equality is known before \(x_0\) subtract that identical part from (1). Choose the uniform \(\ell>0\) so \(\ell\sup\gamma_i<1/2\).

Let \(J_\eta\) be left fractional integration \(J_\eta g(x)=\Gamma(\eta)^{-1}\int_{x_0}^x(x-y)^{\eta-1}g(y)\,dy\). The binomial series and the beta-integral semigroup identity express (1) on the shortened interval as \(\Gamma(r)J_r\) of
\[
 a(x)+\int_{x_0}^x a(y)\,U_r(\gamma(y),x-y)\,dy,\qquad
 U_r(\gamma,s)=\sum_{j\ge1}{1/2\choose j}\frac{\Gamma(r+j)}{\Gamma(r)\Gamma(j)}
                        \gamma^j s^{j-1}. \tag{3}
\]
Indeed the \(j\)-th term of (1) is \({1/2\choose j}\Gamma(r+j)J_{r+j}(a\gamma^j)\) and \(J_{r+j}=J_rJ_j\). The series for \(U_r\), including its \(s\)-derivative and the \(\gamma\)-derivative of that derivative, is uniformly convergent on the indicated bounded parameter range by the geometric ratio bound. This justifies rearrangement for \(a\in L^1\). Fractional integration is injective on \(L^1\) (compose to integer order and take weak derivatives). Thus the expressions (3) agree. Their integral terms are absolutely continuous up to the left endpoint, with endpoint derivative term \(a(x)U_r(\gamma(x),0)=(r/2)a(x)\gamma(x)\). Hence the difference \(w=a_1-a_2\) is absolutely continuous up to \(x_0\) and \(w(x_0)=0\). This last statement includes \(x_0=0\): even though the two \(a_i\)'s separately diverge, their difference equals a difference of integrals \(O(\sqrt x)\). The justified a.e. differentiated equality is
\[
 \left[a'+(r/2)a\gamma\right]_1^2(x)
       +\int_{x_0}^x\left[a\,\partial_s U_r(\gamma,x-y)\right]_1^2(y)\,dy=0. \tag{4}
\]

Here the first bracket is a pointwise nonlinear function of \(a,a'\). For fixed \(y>0\) put \(p=a'\), \(v=p/a+1/(2y)\); then \(v=(m-1)f'/f\) and \(\gamma=4yv^2/(m-1)^2\). The local expression in (4) is \(F(a,p)=p+ya v^2/(m-1)\). Its derivative in \(p\) is \(1+2yv/(m-1)=1+2yf'/f\); its derivative in \(a\) at fixed \(p\) is \(y(-v^2+v/y)/(m-1)\) and has magnitude \(O(1+y^{-1/2})\). These estimates and the positive lower bound on \(\partial_p F\) hold on the entire segment interpolating the pairs \((a_i,a_i')\): the associated \(f^{m-1}\) is the linear interpolation of \(f_i^{m-1}\), so \(f'/f\) is the positive weighted average of \(f_i'/f_i\). Also \(\sqrt y\,|v|\) is uniformly bounded on that segment. For the integral expression in (4), the bounded kernel derivatives in (3) give \(O(1+y^{-1/2})\) for its \(a\)-derivative and \(O(\sqrt y)\) for its \(p\)-derivative: use \(a\partial_a\gamma=-8y v(p/a)/(m-1)^2\) and \(a\partial_p\gamma=8y v/(m-1)^2\).

Apply these bounds to the differences in (4). In particular the coefficient multiplying \(w'\) in the first bracket is the average positive \(\partial_p F\), bounded away from zero. We get
\[
 |w'(x)|\le C(1+x^{-1/2})|w(x)|+
 C\int_{x_0}^x\big((1+y^{-1/2})|w(y)|+\sqrt y\,|w'(y)|\big)\,dy .
\]
Set \(N(x)=\int_{x_0}^x|w'(y)|\,dy\). Then \(|w(y)|\le N(y)\), and the right side is at most \(C'(1+x^{-1/2})N(x)\) since \(N\) is nondecreasing and \(X<1\). The coefficient is integrable even at zero. Grönwall yields \(N=0\), hence equality on the interval. Iterating finitely for each \(X\) proves equality up to the first cap.

## 3. Crossing the cap and recovering the axis

If the first cap starts earlier for one body, their axial heights agree up to that point, then the earlier body's height is fixed at its own top height while the other's is strictly larger for every larger \(t\), even after its cap. Thus the first profile is everywhere no larger, and strictly lower on an open range; one can choose an \(m\)-plane whose two sections are properly nested. Surface area is strictly increasing under proper inclusion of full-dimensional convex bodies in dimension \(m\ge2\): a support gap gives a proper full-dimensional projection inclusion onto a hyperplane perpendicular to some direction orthogonal to the support direction, and continuity of projection volumes and Cauchy's formula give strictness. This contradicts equal data. Thus both cap thresholds coincide and their cap profiles \(h/t\) agree (or both thresholds are \(1\), with equality there by continuity).

If the two axes are different unoriented lines, their **common data function**, rather than either body individually, is invariant under the rotation group fixing each axis. These two groups generate a dense subgroup of \(\mathrm{SO}(n)\). To see this, write the axes as \(e_n\) and \(\cos\theta\,e_n+\sin\theta\,e_{n-1}\), \(\sin\theta\ne0\); for \(v\) perpendicular to both axes their stabilizer Lie algebras give \(v\wedge e_{n-1}\) and \(v\wedge(\cos\theta\,e_{n-1}-\sin\theta\,e_n)\). Together with their brackets and the rotations on the common orthogonal complement this spans \(\mathfrak{so}(n)\). Continuity of central-section areas (sections vary continuously in radial norm, and convex surface area is Hausdorff-continuous) and transitivity on the Grassmannian therefore make the common data constant. Choose the unique radius of a ball giving that constant area, and compare each body to that ball using its own axis in the coaxial result. Both bodies are the ball. \(\square\)