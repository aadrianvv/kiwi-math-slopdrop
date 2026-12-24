# Schneider's projection-area and centroid question: global fixed-width rigidity in three dimensions

Research draft. At the [August 2007 AIM workshop on Fourier analytic methods in convex geometry](https://aimath.org/pastworkshops/fourierconvex.html), [Problem 14(a), p. 5](https://aimath.org/WWN/fourierconvex/fourierconvex.pdf#page=5), Schneider asks whether the areas and centers of gravity of the projections determine a nonsymmetric convex body. The measurements here are the areas and ordinary volume centroids of all orthogonal hyperplane projections, in common ambient coordinates.

**Theorem.** Two convex bodies in \(\mathbb R^3\) of the same constant width, with identical projection areas and projection centroids, are equal. No boundary regularity is assumed. By affine covariance the same holds whenever the bodies have the same ellipsoidal difference body. In particular a three-dimensional body of constant width whose projection centroids are all the projections of a fixed point is a ball centered at that point, with no assumption that its brightness is constant. In every dimension \(d\ge3\), the same two data also determine an arbitrary convex body locally in a \(C^2\)-support-function neighborhood of each ellipsoid. There is no conclusion here about the unrestricted question.

## 1. The kernel of the transverse cosine transform

Write \(P_u=I-uu^\top\). For a smooth body of positive curvature, \(h(v)\) is its support function, \(Q_h=\nabla_S^2h+hI\) on \(v^\perp\), \(s(v)=\det Q_h(v)\) is the surface-area density, and \(x(v)=h(v)v+\nabla_Sh(v)\) is the supporting point with outward normal \(v\). Define the cosine transform \(C\) componentwise by integrating against \(|u\cdot v|\) with spherical surface measure. The projection area and its unnormalized first moment are
\[
 A_K(u)=\tfrac12 C s(u),\qquad M_K(u)=\tfrac12 P_u C(xs)(u). \tag{1}
\]
Indeed orthogonal projection of the boundary has area Jacobian \(|u\cdot v|\), with two preimages almost everywhere in the shadow, and the projected first moment of either preimage uses \(P_u x(v)\). Both transforms only use the even parts in \(v\).

Let \(V\) be a bounded even vector field, interpreted as a distribution, and put \(\phi(v)=v\cdot V(v)\). If \(P_u C V(u)=0\), then
\[
 P_v V(v)+\tfrac1d\nabla_S\phi(v)=0 \tag{2}
\]
as distributions on the sphere. To see this, extend \(CV\) homogeneously of degree one, so \(CV(u)=g(u)u\) with \(g\) homogeneous of degree zero. Ambient divergence gives \(d\,g(u)=H\phi(u)\), where \(H\phi(u)=\int\operatorname{sgn}(u\cdot v)\phi(v)\,dv\). Integration by parts on the sphere gives
\[
 C(\nabla_S\phi-d\phi v)(u)=-u\,H\phi(u).
\]
In each constant coordinate direction \(e\), use \(\operatorname{div}_S(P_v e)=-(d-1)(v\cdot e)\) and the weak derivative of \(|u\cdot v|\); for bounded \(\phi\), this identity follows from smooth approximation as a distribution in \(u\). Therefore the cosine transform of \(P_vV+\nabla_S\phi/d\) vanishes. It is an even distribution and \(C\) is injective there: \((\Delta_S+d-1)C=2\mathcal R\), by the normal-derivative jump at the equator, where the equatorial Funk transform \(\mathcal R\) has a nonzero multiplier in every even harmonic degree. See also the explicit Funk eigenvalues in §3. This proves (2).

## 2. Global fixed-width determination in \(d=3\)

Rescale the common width to two. Then \(h=1+p\), \(p\) odd. Width-two bodies have \(C^{1,1}\) support functions ([Howard, Corollary 2.6](https://people.math.sc.edu/howard/Reprints/published_brightness.pdf#page=6)); one can also see it by averaging the support over small rotations, using \(Q_h(v)+Q_h(-v)=2I\), positivity for each summand, and a uniform Hessian bound. For \(C^{1,1}\) supports we use their almost-everywhere Hessians. Formulas (1) hold for this class: independently smooth each support by small rotations and add a vanishing fraction of the unit ball (convex mixture), preserving width two and obtaining positive smooth curvature. The supports converge in \(W^{2,q}\) for every finite \(q\), with bounded spherical Hessians, so the determinant and position-density expressions converge in \(L^q\); the shadows converge in Hausdorff distance, and their areas and first moments converge. Nothing requires the approximating bodies to have equal data.

Since \(Q_p\) is an odd symmetric \(2\times2\) tensor and \(-I\le Q_p\le I\), the even and odd parts of \(s(v)=\det(I+Q_p(v))\) are
\[
 S(v)=1+\det Q_p(v)\in[0,2],\qquad E(v)=\operatorname{tr}Q_p(v)=(\Delta_S+2)p(v).
\]
The even part of \(x(v)s(v)\), using \(\nabla_Sp(-v)=\nabla_Sp(v)\) as ambient vectors, is
\[
 (S p+E)v+S\nabla_S p.
\]
If two width-two bodies have equal areas, their \(S\) coincide by the even cosine injectivity. If their projection centroids are equal, so are their first moments. Hence for their odd support difference \(f\), (1)–(2) give the weak identity
\[
 3S\nabla_S f+\nabla_S\big((\Delta_S+2)f+Sf\big)=0. \tag{3}
\]

We show that this kernel is zero with constants uniform over all such bodies. Write \(L=-\Delta_S\), put \(a\) equal to the degree-one component of \(f\), and set \(g=f-a\). Use normalized spherical measure for the rest of the proof. Then \(L a=2a\), and all harmonic degrees of \(g\) have eigenvalues \(\lambda\ge12\). The weight satisfies
\[
 \int S\ge 9/16.
\]
Indeed the diameter is two; Jung gives a circumball of radius at most \(\sqrt{3/2}<5/4\). Measuring support from that center and using width two gives an inscribed ball of radius \(>3/4\). Every planar projection thus has area at least \(9\pi/16\); by (1) its rotationally averaged area is \(\pi\int S\).

For \(a(v)=b\cdot v\), the normalized spherical measure of \(|v\cdot\widehat b|>3/4\) equals \(1/4\). This set has \(S\)-mass at most \(1/2\), so its complement has at least \(1/9\) of the total mass of \(S\). On that complement \(|\nabla_S a|^2\ge(7/16)|b|^2\). Consequently
\[
 E_a:=\int S(2a^2+3|\nabla_Sa|^2)
  \ \ge\ c_0\int S a^2,\qquad c_0=2+7/48=103/48. \tag{4}
\]
The inequality is immediate if \(a=0\).

Test (3) against \(\nabla_Sa\) and then \(\nabla_S g\). These are valid by approximation in \(H^2\): in the differentiated term move its gradient onto the test divergence. The first test gives \(3\int S\nabla_S a\cdot\nabla_Sg+2\int Sag=-E_a\). The second, with that mixed term eliminated, gives
\[
 \begin{split}
 \|Lg\|_2^2-2\|\nabla_S g\|_2^2
 &=\int S(3|\nabla_Sg|^2+g Lg)-E_a+\int S a(L-2)g\\
 &\le 6\|\nabla_Sg\|_2^2+2\|g\|_2\|Lg\|_2
       +c_1\|(L-2)g\|_2^2,\qquad c_1=1/(2c_0)=24/103. \tag{5}
 \end{split}
\]
Here (4) and \(-c_0a^2+ab\le b^2/(4c_0)\), followed by \(S\le2\), bound the last two terms on the first line. Since \(\|(L-2)g\|_2^2=\|Lg\|_2^2-4\|\nabla_Sg\|_2^2+4\|g\|_2^2\), the bounds \(\|\nabla_Sg\|_2^2\le\|Lg\|_2^2/12\) and \(\|g\|_2\le\|Lg\|_2/12\) show that the left side minus the upper bound in (5) is at least
\[
 \bigl(1/6-(25/36)c_1\bigr)\|Lg\|_2^2=\|Lg\|_2^2/206 .
\]
Thus \(g=0\); the first test then gives \(E_a=0\), implying \(a=0\) since \(2a^2+3|\nabla_Sa|^2\ge2|b|^2\) pointwise and \(\int S>0\). Therefore \(f=0\) and the bodies coincide.

If all projection centroids of a width-two body are zero, its reflection through the origin has the same areas and centroids, and is equal to it by the theorem. A centrally symmetric constant-width body is a ball. A common projected point other than the origin is handled by translation.

## 3. Quantitative local determination in every dimension

Use unnormalized equatorial measure for the Funk transform \(\mathcal R f(u)=\int_{v\cdot u=0}f(v)\,dv\). Put \(s_d=(d-2)/2\). Its multiplier vanishes on odd harmonics, and on degree \(2k\) is
\[
 |S^{d-2}|\,(-1)^k\,
 \frac{\Gamma(k+1/2)\Gamma((d-1)/2)}{\sqrt\pi\,\Gamma(k+(d-1)/2)}
\]
by Funk–Hecke (the ratio is the normalized Gegenbauer polynomial evaluated at zero). The magnitudes are comparable, with constants depending on \(d\), to \((k+1)^{-s_d}\). Thus \(\mathcal R:L^2\to H^{s_d}\) is bounded and bounded below on the even subspace.

In the projection plane \(u^\perp\), the support is \(h\) restricted to its equator. With \(v\cdot u=0\), set \(P=I-uu^\top-vv^\top\), the projector onto the equatorial tangent space, and extend \(Q_h(v)\) by zero in the radial direction. The projected supporting point is \(y=h(v)v+P\nabla_Sh(v)\), and its projected surface-area density is \(J_h(u,v)=\sigma_{d-2}(P Q_h(v)P)\), the elementary symmetric polynomial of degree \(d-2\). If a \(C^2\) support varies with velocity \(f\), the first variations of area and first moment are
\[
 D A_h[f] (u)=\int_{v\cdot u=0} f(v)J_h(u,v)\,dv,\qquad
 D M_h[f] (u)=\int_{v\cdot u=0} f(v)y(u,v)J_h(u,v)\,dv. \tag{6}
\]
These are the boundary normal-velocity formulas on the projection: the Gauss-map parametrization gives normal velocity \(f(v)\) and Jacobian \(J_h\). They hold in a \(C^2\) neighborhood of the ball with positive curvature, by smooth approximation there if necessary.

The linearization at the ball \(h=1\) is \(f\mapsto(\mathcal R f,\mathcal R(v f))\). It is bounded below from \(L^2\) into the product \(H^{s_d}\) space: the first component controls \(f_{\rm even}\), and the \(j\)-th moment controls \(v_j f_{\rm odd}\), which is even, and \(\sum_j\|v_j f_{\rm odd}\|_2^2=\|f_{\rm odd}\|_2^2\).

Crucially both weights in (6) are polynomials in the ambient coordinates of \(u\), of bounded degree depending only on \(d\), with coefficients in \(v\) depending pointwise polynomially on \(h,\nabla_Sh,\nabla_S^2h\). Use the displayed formulas as polynomial extensions from the incidence \(v\cdot u=0\). Thus the difference from their ball weights is a finite sum of monomials in \(u\) times coefficient functions of \(v\) of sup norm \(O_d(\|h-1\|_{C^2})\), by taking the difference of the two polynomial extensions. Each resulting operator is multiplication by a fixed monomial after applying \(\mathcal R\) to \(f\) multiplied by a bounded coefficient. Fixed smooth multipliers are bounded on \(H^{s_d}\). In particular the difference between the two derivative operators is \(O_d(\|h-1\|_{C^2})\) in \(L^2\to H^{s_d}\), with no higher-derivative smallness.

Integrate this bound along the linear interpolation of two supports in a sufficiently small \(C^2\) ball about \(h=1\). This yields a constant \(C_d<\infty\) such that
\[
 \|h_K-h_L\|_2\le C_d\big(\|A_K-A_L\|_{H^{s_d}}+\|M_K-M_L\|_{H^{s_d}}\big),
\]
and proves local injectivity. Equalities of the two families of projected data are preserved under simultaneous nonsingular affine transformations: \(P_u A\) has kernel \(\mathbb R A^{-1}u\), and is an invertible linear identification from \((A^{-1}u)^\perp\) to \(u^\perp\) after orthogonal projection onto \((A^{-1}u)^\perp\). This multiplies areas by its constant absolute determinant and carries centroids by that linear map; translation adds the projected translation to each centroid. This transfers local injectivity to each ellipsoid and §2 to a shared ellipsoidal difference body.

## Scope against adjacent prior

[Goodey–Weil (2006)](https://doi.org/10.1112/S0025579300000024) reconstruct from directed projection functions defined with different tensor or direction data. The known theorem on volumes and centroids of **central sections**, explicitly mentioned in AIM Problem 14, concerns sections, not shadows. [Goodey–Schneider–Weil (1997)](https://doi.org/10.1112/S0024609396001968) consider width and brightness and prove Baire-typical uniqueness up to translation/reflection; here the measurements distinguish reflection and the global conclusion is for every pair in the stated width class. [Howard (2006)](https://doi.org/10.1016/j.aim.2005.05.015) extends Nakajima's fixed-width, *constant*-brightness characterization without a regularity assumption. Neither requiring constant brightness nor prescribing all projection shapes is part of the centroid-only consequence here. Focused searches for the AIM question, fixed-width projection-centroid determination and the projected-origin symmetry condition did not locate the stated results.
