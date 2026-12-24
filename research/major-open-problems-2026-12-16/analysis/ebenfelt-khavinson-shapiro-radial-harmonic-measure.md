# Radial densities of harmonic measure: a rigidity half-line and nonspherical exponent intervals

*December 18, 2026. Proof draft for independent review.*

## 1. Target and results

For a bounded domain \(\Omega\subset\mathbb R^d\) containing \(0\), consider
\[
d\omega_\Omega^0=C_\Omega |x|^\alpha\,dS(x)\quad\text{on }\partial\Omega,\qquad
C_\Omega=\left(\int_{\partial\Omega}|x|^\alpha\,dS(x)\right)^{-1}.
\tag{1}
\]
[Shapiro's 1999 KTH seminar abstract](https://www.math.kth.se/braket/1999/991112_nr36.pdf#page=7) describes the higher-dimensional power question. [Ebenfelt–Khavinson–Shapiro, *A free boundary problem related to single-layer potentials*, Ann. Acad. Sci. Fenn. Math. 27 (2002), pp. 32–37](https://www.acadsci.fi/mathematica/Vol27/ebenfelt.pdf#page=12) give Conjectures 3.16/3.24 for (1), the rigidity range \(\alpha\ge1-d\) in Theorem 3.25, and cite Reichel for \(\alpha=-d\) with smooth boundary. They completely handle the planar case in Theorem 3.29: nonspherical examples for the exceptional integer powers \(\alpha=-3,-4,\ldots\), all disks containing the pole at \(\alpha=-2\), and only centered disks at other powers, in their stated Smirnov class. Our claims concern \(d\ge3\). Targeted exact-conjecture and exterior overdetermination searches did not find the following higher-dimensional branches, or the open rigidity band below \(1-d\). We use the ordinary Alexandrov–Serrin moving-plane geometry in the exterior argument.

**Rigidity.** If \(d\ge3\), \(\Omega\) is a bounded \(C^{2,\eta}\) domain with connected complement, \(0<\eta<1\), and (1) holds with \(\alpha>-d\), then \(\Omega\) is a ball centered at \(0\). At \(\alpha=-d\), the already known classification is all balls containing \(0\), not only centered balls. Thus the new rigidity range is the open band \(-d<\alpha<1-d\).

**Bifurcation.** For every \(d\ge3\) and each integer \(\ell\ge2\), there is an analytic branch of bounded, strongly convex nonballs with real-analytic boundaries satisfying (1), bifurcating from the unit sphere at \(\alpha_\ell=-(d-1)-\ell\). For every even \(\ell\), there are solutions at every exponent in some punctured open interval about \(\alpha_\ell\). In particular, higher-dimensional failures of rigidity are not confined to isolated integer exponents. Off the resonant powers \(\{-(d-1)-\ell:\ell\ge1\}\), centered balls are the only solutions locally near a centered sphere; the word locally is important. We do not assert a classification of all domains, nor global rigidity in the remaining band \((-d-1,-d)\).

## 2. Shape derivative and axial branches

Write a small radial graph as \(x=R(\theta)\theta\) with \(R=1+u>0\), where \(u\in C^{2,\eta}(S^{d-1})\) has mean zero (scale fixing). Let \(\sigma\) denote normalized spherical measure, \(\Lambda\) the unit-ball Dirichlet-to-Neumann operator, and \(B(u)\) the density of harmonic measure at \(0\) pulled back to the sphere relative to \(\sigma\). The area Jacobian is
\[
J_u=R^{d-1}\left(1+|\nabla_S\log R|^2\right)^{1/2}.
\]
The equation is \(F(\alpha,u)=0\), for the mean-zero \(C^{1,\eta}\)-valued analytic map
\[
F(\alpha,u)=B(u)-\frac{R^\alpha J_u}{\int R^\alpha J_u\,d\sigma}.
\tag{2}
\]
Here powers are analytic in the parameters by \(\exp(\alpha\log R)\) in the Hölder algebra.

For detail on \(B\), normalize the positive Green function as \(G_u=\Phi-v_u\), \(\Phi(x)=|x|^{2-d}/(d-2)\), with \(v_u\) harmonic and taking the boundary value \(\Phi\); then \(-\Delta G_u=|S^{d-1}|\delta_0\) and \(B(u)=-(\partial_\nu G_u)J_u\), evaluated on the radial graph. Use the cutoff radial diffeomorphism \(T_u(x)=(1+\chi(|x|)u(x/|x|))x\) from the fixed ball, with \(\chi=0\) near the origin and \(1\) near the sphere. The pulled-back Laplacian is analytic as an operator \(C^{2,\eta}\to C^{0,\eta}\), since its coefficients are formed by multiplying and inverting \(DT_u\) and taking \(D^2T_u\). The fixed-ball Dirichlet isomorphism, including the trace row, continues analytically by the Neumann series. Its boundary datum \(\Phi\circ T_u\) is analytic since the boundary radius is bounded away from zero. Thus \(v_u\circ T_u\), and then its pulled-back first normal derivative, have the asserted Hölder analyticity. At \(u=0\), \(v_0\) is constant, so its material variation in direction \(\varphi\) is the harmonic extension of \(-\varphi\) and the normal derivative varies by \(-\Lambda\varphi\). The radial fundamental term varies by \((d-1)\varphi\), which cancels against the Jacobian variation in \(B\); the first-order change of unit normal is tangential, so gives no fundamental term. Hence \(D B(0)=-\Lambda\), and
\[
L_\alpha:=D_u F(\alpha,0)=-\Lambda-(\alpha+d-1)I .
\tag{3}
\]
In (3) the derivative of the normalizing denominator is zero by the mean-zero convention.

On the mean-zero Hölder spaces, \(\Lambda:C^{2,\eta}_0\to C^{1,\eta}_0\) is an isomorphism by the classical Neumann problem and removal of the trace constant. The embedding \(C^{2,\eta}\hookrightarrow C^{1,\eta}\) is compact, so \(L_\alpha\) is Fredholm of index zero. The harmonic extension of a spherical harmonic of degree \(j\) shows that \(\Lambda\) has eigenvalue \(j\) on that space. Completeness and Green's identity show that the kernel at \(\alpha_\ell\) is precisely the degree-\(\ell\) space \(\mathcal H_\ell\) and that the range is its \(L^2(\sigma)\)-orthogonal complement (inclusion by Green, equality by index). At nonresonant exponents the implicit function theorem gives the claimed local rigidity.

At a resonant \(\alpha_\ell\), denote the bounded \(L^2\)-projection onto \(\mathcal H_\ell\) by \(\Pi\). Write \(u=\xi+w\), \(\xi\in\mathcal H_\ell\), \(w\perp\mathcal H_\ell\), and solve \((I-\Pi)F(\alpha,\xi+w)=0\) by the analytic implicit function theorem, using the isomorphism (3) on the complements. This gives an analytic \(w(\alpha,\xi)\) with \(w(\alpha,0)=0\) and \(D_\xi w(\alpha,0)=0\) for all nearby \(\alpha\), because (3) preserves each harmonic degree. This construction on the **whole** finite-dimensional kernel commutes with rotations by uniqueness and rotational invariance.

Take \(\xi=sY_\ell\), where \(Y_\ell\) is a nonzero real zonal harmonic about the last axis. The fixed space of the orthogonal group on the perpendicular coordinates in \(\mathcal H_\ell\) is one-dimensional: the coefficients of an invariant homogeneous harmonic polynomial in \((x_d,|x'|^2)\) are determined by its \(x_d^\ell\) coefficient by the Laplace recurrence. Thus the remaining equation \(\Pi F=0\) is the scalar equation
\[
H(\alpha,s)=\frac{\langle F(\alpha,sY_\ell+w(\alpha,sY_\ell)),Y_\ell\rangle}{\langle Y_\ell,Y_\ell\rangle}=0.
\]
It has \(H(\alpha,0)=0\). The analytic extension of \(H/s\) at \(s=0\) is \(-(\alpha-\alpha_\ell)\) by (3), with \(\alpha\)-derivative \(-1\). The analytic implicit function theorem yields \(\alpha=\alpha(s)\) and \(u(s)=sY_\ell+O(s^2)\) in \(C^{2,\eta}\). Small \(C^2\) radial perturbations have uniformly positive principal curvatures and are strictly supporting (nearby parameters by the second derivative of the tangent-plane height, separated parameters by the compact unit-sphere gap). They give strongly convex bodies. The boundary is in fact real analytic in \(\theta\): for \(u=\xi+w(\alpha,\xi)\) and a rotation \(A\), \(u(\theta)\) at \(\theta=A\theta_0\) equals \([A^{-1}\cdot \xi+w(\alpha,A^{-1}\cdot\xi)] (\theta_0)\). Point evaluation is continuous on the Hölder space, and composition with a local analytic section \(A\) of \(A\mapsto A\theta_0\) makes the expression real analytic in \(\theta\). This uses the full kernel complement solution, not only the axial subspace.

For \(s\ne0\) these domains are not centered balls by their nonzero degree-\(\ell\) projection and scale normalization. They are not off-center balls either: in any ball with a pole in its interior the Poisson density is proportional to \(|x|^{-d}\) when the pole is \(0\). For an off-center ball \(|x|\) is nonconstant, so no other power has that density, and our exponents stay near \(\alpha_\ell\ne-d\).

## 3. Even modes yield open intervals, not just special integer exponents

Test (1) against the solid harmonic \(|x|^\ell Y_\ell(x/|x|)\), zero at the pole. For the radial graph of the branch this gives
\[
0=\int Y_\ell R^{\alpha(s)+\ell+d-1}
  \left(1+|\nabla_S\log R|^2\right)^{1/2}\,d\sigma .
\]
At \(s=0\) the power of \(R\) is zero. With \(R=1+sY_\ell+O(s^2)\) and \(\alpha(s)=\alpha_\ell+\alpha'(0)s+O(s^2)\), the quadratic coefficient is
\(\alpha'(0)\int Y_\ell^2+\frac12\int Y_\ell|\nabla_S Y_\ell|^2\). Integration by parts therefore gives
\[
\alpha'(0)=-\frac{\ell(\ell+d-2)}4\,
\frac{\int Y_\ell^3\,d\sigma}{\int Y_\ell^2\,d\sigma}.
\tag{4}
\]

The cubic integral is positive for a zonal harmonic with value \(1\) at its axis whenever \(\ell\) is positive even and \(d\ge3\). One self-contained verification uses
\[
Y_\ell(x)=\int_{S^{d-2}}(x_d+i\eta\cdot x')^\ell\,d\sigma_{d-2}(\eta),\quad |x|=1.
\]
Each homogeneous integrand is harmonic because its complex coefficient vector has zero bilinear square. The average is real by reflection, invariant under the perpendicular orthogonal group, and normalized at the axis. If \(X\) is a standard real Gaussian vector in \(\mathbb R^d\) and \(L_j=X_d+i\eta_j\cdot X'\), then \(\mathbb E L_j^2=0\) and \(\mathbb E L_i L_j=1-\eta_i\cdot\eta_j\). In the exponential moment \(\exp(\sum_{i<j}(1-\eta_i\cdot\eta_j)t_i t_j)\), the coefficient of \(t_1^\ell t_2^\ell t_3^\ell\) uses exactly \(\ell/2\) of every pair. It is positive for almost every triple of directions, which are pairwise distinct almost surely for \(d\ge3\). The Gaussian polar decomposition, with positive radial moment of degree \(3\ell\), gives the claimed spherical cubic positivity. Equation (4) now gives nonzero derivative and thus the stated punctured open intervals. For example, in degree two with the amplitude convention \(Y_2(\theta)=\theta_d^2-1/d\), the slope is \(-2(d-2)/(d+4)\), by the usual sphere moments \(1/d,3/[d(d+2)],15/[d(d+2)(d+4)]\) of one squared coordinate. No claim about interval width or the first nonzero slope order for odd \(\ell\) is needed.

## 4. Global rigidity by inversion and reflection

Let \(\Omega\) satisfy (1), with \(\alpha>-d\). Invert about the unit sphere, \(I(y)=y/|y|^2\). The complement of \(\Omega\) together with infinity becomes a compact connected body \(K\) containing a neighborhood of \(0\); its exterior is the inversion of \(\Omega\setminus\{0\}\). The Kelvin transform
\[
U(y)=1-(d-2)|y|^{2-d}G_\Omega(0,I(y))
\]
is harmonic in this exterior, equals \(1\) on \(\partial K\), and tends to \(0\) at infinity, since the normalized fundamental singularity of \(G\) is \(|x|^{2-d}/(d-2)\). The maximum principle gives \(0<U<1\) outside \(K\). With \(\nu\) directed from \(K\) into its exterior its normal derivative is
\[
\partial_\nu U=-g(|y|),\qquad g(r)=C r^{-(\alpha+d)},\quad C>0 .
\tag{5}
\]
Indeed \(G=0\) at the interface, so on differentiating the Kelvin product the multiplier derivative disappears and the magnitude multiplier on the derivative is \(r^{2-d}r^{-2}=r^{-d}\), while the original density at \(I(y)\) is proportional to \(r^{-\alpha}\). The sign follows also from the exterior maximum principle. The same argument below works for any positive differentiable radial flux \(g\) with \(g'<0\). The Green solution and its Kelvin transform are \(C^{2,\eta}\) up to the interface locally by Schauder theory.

Fix a unit vector \(e\), and reflect across \(y\cdot e=\lambda\) by \(R_\lambda\), with linear reflection \(R\). For \(\lambda\) just below \(m=\max_K y\cdot e\), the reflected closed cap \(K\cap\{y\cdot e>\lambda\}\) lies in \(K\). To check the start, the outer normal is \(e\) at all support points with height \(m\); by compactness \(\nu\cdot e\ge 1/2\) on boundary points with height sufficiently close to \(m\). A uniform short segment in the direction \(-e\) from those points lies in \(K\), by the local signed-distance expansion. For each cap point use the rightmost boundary point on its line parallel to \(e\); the original and reflected cap point are within \(2(m-\lambda)\) on the inward segment of this rightmost point. This proves the initial inclusion.

Decrease \(\lambda\) towards \(0\) as long as inclusion holds at every preceding plane. Whenever inclusion holds, the function \(W(y)=U(R_\lambda y)-U(y)\) is nonnegative on the open common exterior in the strict right half-space: it is harmonic there, zero on the plane, nonnegative where the reflected point hits \(\partial K\), zero if the unreflected point hits \(\partial K\) and its reflection is a limit of exterior points, and tends to zero at infinity. Apply the ordinary maximum principle with exhaustion. This does not require the common exterior to be connected.

If inclusion stops at \(\lambda_*>0\), it still holds at that limiting plane by closedness. Take cap points with failed reflections for a sequence of planes approaching \(\lambda_*\) from below. Their limits are a cap point \(q\in K\) and its reflection \(p=R_{\lambda_*}q\in\partial K\). If \(q\) lies strictly off the plane, it belongs to \(\partial K\), since reflecting an interior neighborhood would otherwise give an interior neighborhood of \(p\). Locally near \(p\) there is one-sided inclusion of the reflected smooth body in \(K\), hence the normals satisfy \(R\nu(q)=\nu(p)\). The short exterior ray at \(q\) in the direction \(\nu(q)\) is in the common exterior and \(W(q)=0\). Its one-sided derivative is
\[
D_{\nu(q)}W(q)=g(|q|)-g(|p|)<0
\]
since \(|q|^2-|p|^2=4\lambda_*(q\cdot e-\lambda_*)>0\). This contradicts \(W\ge0\).

Otherwise \(q=p\) lies on the plane and \(\nu(p)\cdot e=0\). Indeed a positive dot product would make the local body the left side of a graph over \(e^\perp\), so the two approximating reflected points with the same perpendicular coordinate and decreasing \(e\)-coordinate could not exhibit failed inclusion; a negative dot product would put \(p+te\) in \(K\) and \(p-te\) outside for small \(t>0\), contradicting limiting inclusion. Now the short ray \(p+t(e+\nu(p))\), \(t>0\), lies in the common exterior since its reflection has direction \(-e+\nu(p)\). We have \(W(p)=0\) and zero first jet by \(\nabla U(p)=-g(|p|)\nu(p)\) and orthogonality. The second derivative in the ray direction is
\[
D^2W(p)[e+\nu,e+\nu]=-4D^2U(p)[e,\nu]
=4g'(|p|)\frac{\lambda_*}{|p|}<0.
\]
The last equality differentiates (5) tangentially in direction \(e\); \(\nabla U\cdot D_e\nu=0\) because the normal is unit. Taylor expansion along the two exterior rays justifies this calculation with one-sided jets. Again \(W\ge0\) is contradicted. These two direct sign contradictions avoid any strict comparison or corner nondegeneracy assumption.

Consequently inclusion reaches the plane through \(0\) for every direction \(e\). Using both \(e\) and \(-e\) gives equality under every reflection through the origin. A connected body containing \(0\) and invariant under these reflections is a centered ball (its set of radii is an interval). Inverting back proves the rigidity claim. At \(\alpha=-d\), (5) is constant and the argument instead uses the known [Reichel exterior symmetry theorem](https://doi.org/10.1007/s002050050034) as in the 2002 source; inversion of a sphere containing \(0\) gives a sphere, not necessarily centered, and its Poisson kernel verifies the converse.
