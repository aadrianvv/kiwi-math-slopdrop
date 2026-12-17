# Local and generic determination by intrinsic volumes of central sections

Research proof, 17 December 2026. The curvature-weighted and Fredholm arguments have been independently checked.

Let \(K\subset\mathbb R^N\) be an origin-symmetric convex body with gauge \(g_K=h_{K^\circ}|_{S^{N-1}}=1/\rho_K\). For \(1\le i\le k<N\) let
\[
  \mathcal D_{i,k}(K)(P)=V_i^{(k)}(K\cap P),\qquad P\in\mathrm{Gr}(N,k),
\]
where the intrinsic volumes use the Steiner normalization in each \(k\)-plane. In Gardner's original \(N=3,k=2,i=1\) problem this is half the perimeter. The following is **local**, not the unrestricted uniqueness conjecture.

**Theorem.** For every \(N\ge3\), every given \(2\le k<N\), and every \(1\le i\le k\):

1. The map \(\mathcal D_{i,k}\) is injective on some common \(C^2\) gauge neighborhood of the Euclidean unit ball (two arbitrary bodies in the neighborhood, not only an analytic deformation of the ball). There is there a two-sided local stability estimate in \(L^2\) gauge norm and the section-data norm (1) below.
2. Let \(g\) be any smooth even positive gauge with \(\nabla^2g+gI>0\) on the tangent bundle of the ambient sphere. On the interpolated gauges \(g_t=1+t(g-1)\), \(0\le t\le1\), all but finitely many \(t\) are centers of \(C^2\) neighborhoods on which that same two-body uniqueness and stability hold. In particular such neighborhoods form an open dense region in the \(C^2\) space of origin-symmetric convex-body gauges. For fixed \(N\) one may take the intersection over the finitely many \(i,k\) simultaneously.

The \(k=1\) case is elementary radial determination and is omitted. For \(i=k\), volume data already give global uniqueness by the ordinary spherical Radon transform, so the new interest is \(i<k\). Smoothness of the centers in (2) is needed for the microlocal proof, but the two nearby bodies need only have \(C^2\) gauges. Condition \(\nabla^2 g+gI>0\) is the standard positive-curvature support-function condition for the polar body.

## 1. Data norm and the unweighted model

Write \(\mathcal W=\mathrm{Gr}(N,k+1)\), with normalized Haar measure (a single point if \(N=k+1\)). For \(W\in\mathcal W\), the restriction of any \(k\)-plane datum \(D\) to \(P\subset W\) becomes an even function \(D_W(n)=D(W\cap n^\perp)\) on \(S(W)\cong S^k\). Put \(s=(k-1)/2\) and define
\[
       \|D\|_{\mathcal Y}^2
       =\int_{\mathcal W}\|D_W\|_{H^s(S(W))}^2\,dW.                    \tag{1}
\]
Use any consistent invariant surface measure in the Sobolev norms. The weighted and unweighted Funk transforms within \(W\) are written
\[
  F^W_b f(n)=\int_{S(W)\cap n^\perp} b(n,u)f(u)\,d\sigma_{k-1}(u),
  \qquad F^W=F^W_1 ,
\]
where the integration measure here is the ordinary surface area. The classical Funk–Hecke formula gives \(F^W:L^2_{\mathrm{even}}\to H^s_{\mathrm{even}}\) a bounded inverse. For completeness, on the harmonics of degree \(2j\) its eigenvalue is
\[
 |S^{k-1}|\frac{C_{2j}^{s}(0)}{C_{2j}^{s}(1)}
   = |S^{k-1}|\,(-1)^j
      \frac{\Gamma(j+s)\Gamma(2s)\Gamma(2j+1)}
           {\Gamma(s)\Gamma(j+1)\Gamma(2j+2s)} ,
\]
whose absolute value is comparable to \((j+1)^{-s}\) by the gamma-ratio estimate (and the eigenvalue at zero is nonzero). This implies the asserted isomorphism by the spectral definition of Sobolev norm. The constants are independent of \(W\).

We will use the following elementary uniform bound for weighted transforms, including nonsmooth source dependence. Suppose \(b\) on the incidence \(n\cdot u=0\) has an extension to \(S(W)\times S(W)\) with
\[
      B_M(b)=\sup_{u\in S(W)}\|b(\,\cdot\,,u)\|_{C^M(S(W))}<\infty .
\]
Then \(\|F_b^W\|_{L^2\to H^s}\le C_k B_M(b)\) for some sufficiently large fixed \(M=M(k)\). Indeed, expand in an orthonormal spherical-harmonic basis in the \(n\) variable. Integration by parts with \((I-\Delta_n)^m\) bounds the supremum of each angular coefficient \(b_{\ell j}(u)\) by \(C(1+\ell)^{-2m}B_{2m}(b)\). Each term is the ordinary Funk transform of \(b_{\ell j}f\), multiplied on the output by \(Y_{\ell j}(n)\). The multiplier operator norm on \(H^s\) grows at most polynomially in \(\ell+1\), by the integer derivative product rule, Sobolev embedding on the eigenfunction, and interpolation to \(s\). The number of harmonics in each degree is polynomial in \(\ell+1\). Choose \(m\) so that the resulting operator-norm series is summable. The same coefficient estimate ensures uniform convergence of the harmonic expansion, so termwise integration is valid first for bounded \(f\), hence by bounded extension. No derivatives in \(u\) are required in this bound. Parities are imposed on the complete kernel, not on individual terms: use the bounded unweighted map on all \(L^2\) termwise, then restrict and invert on the even part for a separately antipodal kernel.

## 2. Exact first variation as a weighted Funk transform

Fix \(W\) and \(P=W\cap n^\perp\). For smooth gauges interpolate \(g_\theta=(1-\theta)g_0+\theta g_1\) and put \(f=g_1-g_0\). As convex combinations of support functions, these are support functions of convex bodies, hence gauges of their polars. In the applications below \(g_\theta>0\) and \(\nabla^2 g_\theta+g_\theta I\) is positive definite, by endpoint assumptions. At an incidence \((n,u)\) define, as operators in \(W\),
\[
 Q=I-uu^\top-nn^\top,\quad E=\mathrm{im}(Q),\quad
 v=Q\nabla g(u),\quad H=Q(\nabla^2g(u))Q,\quad
 a=\sqrt{g(u)^2+v^\top v}.
\]
The ambient sphere gradient and Hessian can first be restricted to \(W\), extending the tangent Hessian by zero in the radial direction. On the incidence, \(E=T_uS(P)\), and restricting the Hessian to \(E\) gives the intrinsic Hessian on the totally geodesic smaller sphere. The first and outward positive second fundamental forms of the radial graph \(x(u)=g(u)^{-1}u\) in \(P\) are
\[
 I_x=g^{-2}I_E+g^{-4}vv^\top,\qquad
 II_x=a^{-1}(I_E+g^{-1}H|_E).
\]
For example, the standard radial formulas with \(\rho=1/g\) give the second numerator \(\rho^2 I_E+2\nabla \rho\nabla \rho^\top-\rho\,\nabla^2\rho\); substituting \(\rho\) cancels the two gradient-square terms. Dividing by \(\sqrt{\rho^2+|\nabla\rho|^2}\) gives the displayed \(II_x\). The Weingarten matrix \(I_x^{-1}II_x\), extended by zero on \(E^\perp\), is thus
\[
 M_g(n,u)=\frac{g^2}{a}
       \left(Q-\frac{vv^\top}{a^2}\right)
       \left(Q+\frac{H}{g}\right).                                   \tag{2}
\]
Its nonzero eigenvalues are the principal curvatures; positive definiteness follows from \(gI+\nabla^2g>0\). The elementary symmetric coefficient \(\sigma_j(M_g)\) means the sum of the principal \(j\)-minors, so the extra zero eigenvalues of (2) are immaterial; \(\sigma_0=1\).

The normal is \((gu+v)/a\), the surface Jacobian from \(u\) is \(a g^{-k}\), and the normal velocity along \(g_\theta\) is \(-f/(g_\theta a)\). Their product is \(-f g_\theta^{-(k+1)}\). For the Steiner convention, the shape derivative of \(V_i\) is \(\omega_{k-i}^{-1}\int V_{\rm normal}\sigma_{k-i}(\kappa)\,dS\): to see this, differentiate volume of the parallel body at offset \(h\) along the family. Its normal speed is unchanged, and the surface element acquires \(\prod_j(1+h\kappa_j)\). Compare coefficients of \(h^{k-i}\) in the Steiner volume polynomial, where \(\omega_j\) is the unit \(j\)-ball volume and \(\omega_0=1\). Thus the exact derivative and integrated difference are
\[
 \frac{d}{d\theta}\mathcal D_{i,k}(K_{g_\theta})_W
       =-F^W_{b_{g_\theta}} (f|_{S(W)}),\qquad
 b_g(n,u)=\omega_{k-i}^{-1}g(u)^{-(k+1)}\sigma_{k-i}(M_g(n,u)).         \tag{3}
\]
Both \(u\) and \(n\) may be negated independently without changing the weight. At \(g=1\), (2) is \(Q\) and the weight on incidence is the positive constant
\[
             b_*=\omega_{k-i}^{-1}\binom{k-1}{k-i}.
\]

The same formula (2)–(3) extends \(b_g\) off incidence: retain the displayed matrix expression for \(Q\) even if it is not a projection. The real denominator \(\sqrt{g^2+v^\top v}\) stays uniformly positive whenever \(g\) is bounded away from zero. Consequently for gauges near any fixed positive gauge in \(C^2\) we have
\[
         B_M(b_{\widetilde g}-b_g)
                  \le C_{g,M}\|\widetilde g-g\|_{C^2(S^{N-1})}.       \tag{4}
\]
This follows by differentiating the finite rational/square-root formula in \(n\) only: its coefficients are \(g(u)\), the gradient, and the Hessian at \(u\), never source derivatives of higher order. Constants are uniform over \(W\). In particular one may compare to the off-incidence extension of \(b_1\), whose restriction is \(b_*\) even if that extension is not constant off incidence. The smooth formula, (4), and the weighted-transform bound give the integrated difference identity also for \(C^2\) gauges in a neighborhood with positive curvature, by smooth even support-function approximation (e.g. averaging rotated supports against smooth approximate identities). Convergence in \(C^2\) gives convergence of the right-hand side in the data norm and uniform convergence of the bodies and their sections; intrinsic volumes are continuous in this convergence. The latter follows also by evaluating the Steiner polynomials at finitely many fixed offsets.

## 3. A normalized linear operator and stability near the ball

Let \(X=L^2_{\mathrm{even}}(S^{N-1})\) and \(\mathcal H=\int_{\mathcal W}^{\oplus}L^2_{\mathrm{even}}(S(W))\,dW\). Restrictions are interpreted for almost every \(W\); invariant disintegration gives \(\int_W\|f|_{S(W)}\|_2^2\,dW=c_{N,k}\|f\|_2^2\) with \(c_{N,k}>0\), or equality with probability measures. Define
\[
       (L_g f)_W=(F^W)^{-1} F^W_{b_g}(f|_{S(W)}).
\]
This is a bounded \(X\to\mathcal H\) operator. Equations (4) and the weighted bound imply \(C^2\)-to-operator-norm local Lipschitz continuity. For \(g=1\), \(L_1\) is the isometric restriction family times a fixed nonzero constant, so it is bounded below. If \(L_g\) is bounded below by \(c>0\) at a reference gauge, take a small \(C^2\) convex neighborhood with \(\|L_{\widetilde g}-L_g\|<c/2\) on the whole neighborhood. Then for any \(g_0,g_1\) in it, (3) and \((F^W)^{-1}\) give
\[
   \left\|\big((F^W)^{-1}
           (\mathcal D_{i,k}(K_{g_1})_W-\mathcal D_{i,k}(K_{g_0})_W)\big)_W\right\|_{\mathcal H}
        =\left\|\int_0^1 L_{(1-\theta)g_0+\theta g_1}(g_1-g_0)\,d\theta\right\|
        \ge \tfrac c2\|g_1-g_0\|_{2}.                                \tag{5}
\]
The matching upper bound follows from boundedness of these operators. The left side is equivalent to the norm (1). This proves the near-ball statement and explains why having a pointwise infinitesimal isomorphism only, without an operator-norm estimate, would not suffice.

## 4. Ellipticity and an ambient compactness argument

Take a smooth gauge \(g\) with positive curvature as in the theorem. On each \(W\), identify even functions with scalar functions on \(\mathbb RP^k\) (use the corresponding smooth densities or half-densities). The incidence kernel is locally \(b_g(n,u)\delta(n\cdot u)\), up to a nonvanishing density, so it is a classical FIO of order \(-s\). Its canonical relation is a graph: on local unit lifts at an incidence the cotangent pair is
\[
              (n,\tau u;\ u,-\tau n),\qquad \tau\ne0.
\]
Given a source covector at \([u]\), the line \([n]\) is uniquely its metric-dual line and then \(\tau\) is fixed after choosing a local lift. Changing a lift respects the projective cotangent identifications. The inverse is similarly unique, smoothly. Thus passing to projective space is essential to remove the sign doubling; there is one incidence graph with nonvanishing symbol, not two potentially cancelling branches. This uses the standard conormal-kernel, graph-composition and elliptic-parametrix calculus (Hörmander's FIO calculus, or [Homan–Zhou §2 for the weighted Radon setting](https://link.springer.com/article/10.1007/s12220-016-9729-4)). Since the unweighted \(F^W\) is an isomorphism, its exact inverse agrees with a reverse-graph parametrix modulo smoothing, using the isomorphism on every Sobolev space. Therefore
\[
         B^W_g=(F^W)^{-1} F^W_{b_g}
\]
is an elliptic classical order-zero pseudodifferential operator. The modulus of its principal symbol is bounded below, uniformly in \(W\): up to the exact common density factors it is the strictly positive \(b_g\) evaluated at the incidence specified by the graph. The compact parameter family is smooth after using local smooth orthogonal frames for \(W\). Applying sharp Gårding to \((B^W_g)^*B^W_g\) after subtracting a smaller positive constant gives
\[
       \|B^W_g h\|_2^2
            \ge c_g\|h\|_2^2-C_g\|h\|_{H^{-1/2}(S(W))}^2             \tag{6}
\]
with constants uniform in \(W\); the bound uses only finitely many symbol seminorms, which are uniform in these finitely many frame charts.

The integrated remainder \(\int_W\|f|_{S(W)}\|_{H^{-1/2}}^2\,dW\) is a compact positive quadratic form on \(X\). Here is a direct proof, since a compact estimate on each \(W\) by itself does not imply this. Truncate the spherical harmonics of \(S(W)\) at degree \(D\); the integrated high tail is at most \(C/(D+1)\|f\|_2^2\), by invariant disintegration. In low degrees each coefficient of the restricted \(f\) is a finite linear combination with bounded measurable coefficients in \(W\) of
\[
          W\longmapsto R(u^\alpha f)(W),\qquad
          Rf(W)=\int_{S(W)}f(u)\,d\mu_W(u) ,
\]
where \(\mu_W\) is normalized surface measure. Indeed choose measurable orthonormal frames for \(W\) and rotate a fixed basis of homogeneous harmonic polynomials through degree \(D\); their ambient monomial coefficients stay bounded. \(R\) is compact: \(R^*R\) is the rotation-invariant integral operator whose kernel, up to a fixed positive normalization, is
\[
                  (1-(u\cdot v)^2)^{-(N-k-1)/2}.                    \tag{7}
\]
To derive (7), condition on the first point \(u\), choose the uniform \(W\) containing it, then choose \(v\) uniformly from \(S(W)\). The density in \(u\cdot v\) is proportional to \((1-x^2)^{(k-2)/2}\) rather than the ambient \((1-x^2)^{(N-3)/2}\). The conditional angular distributions are rotation invariant about \(u\). The singularities at \(v=\pm u\) are uniformly integrable (the radial integral is \(O(\varepsilon^k)\)); truncating them makes the kernel bounded and Hilbert–Schmidt, while the error tends to zero in operator norm by Schur's test. Thus \(R^*R\), hence \(R\), is compact. Multiplication of the source by the finitely many \(u^\alpha\) and bounded coefficients on the Grassmannian preserves compactness. This proves compactness of every low truncation and the tail bound proves the claim. For \(N=k+1\) there is one \(W\), and the same argument gives the constant kernel in (7).

Integrating (6) now yields \(A_g=L_g^*L_g\ge c'I-Q'\) for a positive compact operator \(Q'\) on \(X\). Since \(A_g+Q'\) is self-adjoint and bounded below in quadratic form by \(c'>0\), it is invertible. Therefore \(A_g\) is Fredholm of index zero. This argument uses all \((k+1)\)-planes and does not assume that almost-everywhere invertibility of the individual restricted operators gives a uniform inverse.

## 5. Analytic Fredholm on the gauge path

For \(g_t=1+t(g-1)\), all real \(t\in[0,1]\) are strictly positive with positive curvature, so \(A_{g_t}\) is Fredholm. The map \(t\mapsto L_{g_t}\) is operator-norm holomorphic on a complex neighborhood of \([0,1]\): in (2)–(3), replace \(v^\top v\) by the complex bilinear expression (already the displayed formula); the squared denominator has positive real part uniformly in a small tube since the real denominator is bounded away from zero, including off incidence. Use the same holomorphic square-root branch in every frame. The extensions are holomorphic in the norm \(B_M\) by uniform bounds on the finitely many \(n\)-derivatives of the explicit formula; the harmonic-expansion estimate in §1 transfers this to the operator norm. We work in the complexified Hilbert spaces, and
\[
                  A(t)=L_{g_{\bar t}}^*L_{g_t}
\]
is holomorphic (the adjoint conjugates the antiholomorphic parameter) and equals \(A_{g_t}\) at real \(t\). Shrink to a connected complex neighborhood of \([0,1]\) on which all \(A(t)\) are Fredholm of index zero, using openness of Fredholmness and compactness of the real interval. At \(t=0\) this is a nonzero constant times the identity, so the analytic Fredholm theorem gives a discrete noninvertible set. It meets \([0,1]\) in finitely many points. At each good \(t\), \(L_{g_t}\) is bounded below, and (5) gives the claimed two-body neighborhood and stability. The neighborhood property is open, and density follows by taking good \(t\to1\); arbitrary \(C^2\) gauges can be approximated in \(C^2\) by smooth positive-curvature gauges by averaging rotations of the support and adding a small Euclidean support function. Evenness and convexity are preserved. No assertion about equality of far-apart gauges is made.

## Scope and prior

Gardner's original perimeter question is *Geometric Tomography* (1995), Problem 7.5, p. 258; it is Problem 7.6, p. 289 in the 2006 second edition, as recorded precisely in [Yaskin, JMAA 2010, §1](https://www.math.ualberta.ca/~vladyaskin/papers/Perimeters.pdf#page=1). [Gardner's AIM talk, p. 18](https://aimath.org/pastworkshops/talks/gardner_richard.pdf#page=18) states it for origin-symmetric star bodies. The present near-sphere \(C^2\) gauge neighborhood is automatically convex; the general open-dense statement is only in the convex class. The all-dimensional intrinsic-volume generalization is [Ryabogin–Yaskin–Zvavitch, §3 Question 1](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=4).

[Alfonseca–Nazarov–Ryabogin–Yaskin, *Analysis and Geometry Near the Unit Ball*, §7 Problems 3 and 4](https://www.math.ualberta.ca/~vladyaskin/papers/SurveyANRY.pdf#page=22) distinguish the constant-perimeter sphere characterization and the general two-body version; they explicitly lacked even a near-ball result. Our theorem supplies a \(C^2\) neighborhood for both, and then open-dense local rigidity. Their §2 says they usually measure closeness in Hausdorff distance; **the present result does not give a Hausdorff neighborhood** and should not be stated as solving that stronger version.

The [Rusu 2008 dissertation, abstract and Chapter 1](https://people.math.sc.edu/howard/Theses/rusu.pdf) gives analytic one-parameter isolation of the ball for sectional perimeters, not two-body local injectivity or an open dense set. Howard–Nazarov–Ryabogin–Zvavitch are credited for the one-ball case for \(C^1\) origin-symmetric star bodies of revolution (their preprint as reported in [Yaskin, §1 and reference 3](https://www.math.ualberta.ca/~vladyaskin/papers/Perimeters.pdf#page=1)); we do not need a broader prior claim. [Yaskin 2010](https://www.math.ualberta.ca/~vladyaskin/papers/Perimeters.pdf) gives global uniqueness for central-section surface measures of symmetric polytopes. The present ingredient is the structured curvature-weighted transform plus the averaged compact remainder, not a new unweighted Funk theorem. Targeted searches did not locate the same \(C^2\)-local or open-dense conclusions; that is not certified priority.
