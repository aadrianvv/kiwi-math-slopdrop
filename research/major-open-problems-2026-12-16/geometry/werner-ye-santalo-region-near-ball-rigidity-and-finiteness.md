# Homothetic Santaló regions: a universal small-factor regime, near-ball rigidity, and finiteness

For a full-dimensional convex body \(K\subset\mathbf R^d\), \(d\ge2\), let
\[
 V_K(x)=|(K-x)^\circ|=\frac1d\int_{S^{d-1}}(h_K(n)-x\cdot n)^{-d}\,d\sigma(n),
 \qquad A_c(K)=\{x\in\operatorname{int}K:V_K(x)\le c\}.
\]
Only \(c>\min V_K\) is considered, so the region is a full-dimensional compact convex body. Homothety \(A_c(K)=z+\lambda K\) means a translation and a positive scalar, necessarily \(0<\lambda<1\).

**Theorem.** (i) For each dimension \(d\) there is a universal \(\lambda_d>0\) such that any convex body with one homothetic Santaló region of factor \(0<\lambda<\lambda_d\) is an ellipsoid. (ii) For each \(\lambda_{\max}<1\), there is a Hausdorff neighborhood of the ball, up to affine transformation, in which every homothety of factor \(0<\lambda\le\lambda_{\max}\) forces an ellipsoid. Away from the collapsing endpoint the proof also gives a linear error bound in normalized coordinates. (iii) Every nonellipsoid has at most finitely many homothetic Santaló regions. No symmetry, initial regularity, or prescribed homothety center is needed.

This concerns the Santaló-region arm of [Werner–Ye's generalized homothety conjecture, §4 (2009 preprint/2011 publication)](https://arxiv.org/pdf/0911.0642#page=15). It does not decide the unrestricted single-level problem. Their level parameter is \(t=1/c\); [Theorem 4(iii)](https://arxiv.org/pdf/0911.0642#page=16) treats sufficiently small \(t\) for \(C^2_+\) bodies. The basic convexity and smoothing of Santaló regions are due to [Meyer–Werner (1998), Proposition 1](https://case.edu/artsci/math/werner/publications/santalo1.pdf#page=3), with a volume-normalized threshold. Our dimension-only small-factor theorem is at the opposite (collapsing-region) endpoint. In (iii) the near-boundary asymptotic mechanism is therefore prior in the smooth fixed-center formulation; the conclusions use automatic regularity, unconstrained centers, both endpoints and the absence of an interior accumulation. The positive kernel and local rigidity proof here are different from near-ball results for flotation bodies. No exact Santaló small-factor, near-ball, or finite-exception theorem was found in the targeted search.

## 1. Analytic region map and its derivative at a ball

The displayed volume formula follows by polar integration. On \(\operatorname{int}K\) it gives a real-analytic function with
\[
 D^2V_K(x)[v,v]=(d+1)\int (v\cdot n)^2(h_K(n)-x\cdot n)^{-d-2}\,d\sigma(n)>0\quad(v\ne0).
\]
It is proper there: \((K-x)^\circ\) contains the fixed-radius ball of radius \(1/\operatorname{diam}K\), and also the point \(n/(h_K(n)-x\cdot n)\) for any supporting direction \(n\). At a nearest boundary point choose an outer supporting normal, so this latter distance tends to infinity as \(x\) approaches \(\partial K\); the cone over a ball's equatorial disk gives polar volume tending to infinity. The unique minimum is the Santaló point. Every level body \(A_c\) for \(c>\min V_K\) has real-analytic boundary and positive Gauss curvature by the analytic level-set theorem, nonzero gradient, and positive definite Hessian. Thus even one homothetic level forces the original \(K\) to have analytic \(C^2_+\) support.

Let \(B\) be the unit ball, fix \(0<\lambda_0<1\), and put \(c_0=V_B(\lambda_0 e_1)\). For arbitrary real continuous \(h\) sufficiently close to 1, use \(V_h(x)\) for the integral in the display wherever the denominator is uniformly positive. It is analytic in the \(C(S^{d-1})\) parameter and \(x\) in a neighborhood of \(|x|=\lambda_0\), by the uniformly convergent power series for the reciprocal. Let \(x=x(h,c,u)\) solve
\[
 \nabla V_h(x)=v u,\qquad V_h(x)=c,
\]
near \(x=\lambda_0 u,\ v=|\nabla V_B(\lambda_0u)|>0\). The bordered implicit system has invertible derivative in \(x,v\), since the Hessian is positive definite on \(u^\perp\). This can be used as a single analytic implicit function theorem in the spaces of continuous \(u\)-indexed \(x,v\): the linearization at the ball acts by a pointwise continuous family of invertible matrices with uniformly bounded inverses. Thus \(H(h,c)(u)=u\cdot x(h,c,u)\) is a \(C(S^{d-1})\)-valued analytic function of \(h,c\). For actual support functions it is the region support, as convexity implies \(u\cdot(y-x)\le0\) for any \(V_h(y)\le c\), and the solution itself is in that level.

Define the spherical integral operator \(\mathcal K\) with kernel \((1-\lambda_0 u\cdot n)^{-d-1}\), and denote its spherical-harmonic eigenvalues by \(a_\ell\). At \(h=1,c=c_0\), \(|\nabla V_B(\lambda_0 u)|=a_1>0\), since the first-degree zonal function is \(t=u\cdot n\). Differentiating the level equation at fixed \(c_0\) yields
\[
 D_h H(1,c_0)f=a_1^{-1}\mathcal K f .
 \tag{1}
\]
Affine covariance of the polar volume gives \(a_2/a_1=\lambda_0\): if \(L_\epsilon=I+\epsilon M\) with \(M\) real symmetric trace zero, then \(h_{L_\epsilon B}(u)=1+\epsilon u^TMu+O(\epsilon^2)\), and \(V_{L_\epsilon B}(L_\epsilon x)=|\det L_\epsilon|^{-1}V_B(x)\). The level radius on the original ball therefore changes only by \(O(\epsilon^2)\) at threshold \(c_0\); differentiating its transformed support yields \(D_h H(u^TMu)=\lambda_0 u^TMu\). These functions span all harmonics of degree two.

Moreover \(a_0>a_1>a_2>a_3>\cdots>0\). In fact
\[
 (1-\lambda_0 t)^{-d-1}=\Gamma(d+1)^{-1}
 \int_0^\infty q^d e^{-q} e^{q\lambda_0 t}\,dq .
\]
For \(w>0\) the Funk–Hecke eigenvalue of \(e^{wt}\) in degree \(\ell\) is a positive common factor times \(w^{-(d-2)/2}I_{\ell+(d-2)/2}(w)\), with \(I_\nu\) the modified Bessel function (the formula follows by integrating the Jacobi Rodrigues identity by parts). For \(\nu\ge0\), the standard integral representation \(I_\nu(w)=[(w/2)^\nu/(\sqrt\pi\,\Gamma(\nu+1/2))]\int_{-1}^1 e^{wt}(1-t^2)^{\nu-1/2}dt\) and integration by parts give
\(I_{\nu+1}(w)/I_\nu(w)=\int t e^{wt}(1-t^2)^{\nu-1/2}dt/\int e^{wt}(1-t^2)^{\nu-1/2}dt\in(0,1)\).
This proves the strict ordering before and after the positive mixture. Interchanging the mixture and Funk–Hecke integrals is valid by domination with \(q^d e^{-q(1-\lambda_0)}\).

## 2. Affine normalization and local rigidity

Let \(\Pi_{\le2}\) be the finite-rank orthogonal projection onto spherical harmonics of degrees 0, 1, 2, also acting on continuous functions by the same coefficient integrals. Put \(E=\ker\Pi_{\le2}\). Every convex body sufficiently close to \(B\) can be changed by a small affine transformation so that its support is \(1+f,\ f\in E\). Indeed, write the linear part as a symmetric positive definite \(L\) near \(I\), and the translation \(y\). The low coefficients of \(h_K(L^T u)+y\cdot u\) are analytic in \(L,y\) with continuous Banach parameter \(h_K\), even if \(h_K\) is not differentiable. For a test harmonic \(Y\), change variables \(n=L^T u/|L^T u|\); the first term's coefficient becomes
\[
 |\det L|^{-1}\int h_K(n)\,|L^{-T}n|^{-d-1}
                 Y\!\left(\frac{L^{-T}n}{|L^{-T}n|}\right)\,d\sigma(n).
\]
At the ball the derivative in symmetric \(M\) and translation \(y\) is just \(u^TMu+y\cdot u\), a linear isomorphism onto degrees 0, 1, 2. The finite-dimensional implicit function theorem with the indicated parameter gives the normalization. The normalized support still tends uniformly to 1 whenever the original does. Invertible affine changes preserve the homothety factor and change the unnormalized threshold by the reciprocal absolute determinant.

For \(f\in E\), project the possible support equation onto \(E\):
\[
 \Phi(f,c,\lambda)=(I-\Pi_{\le2})\big[H(1+f,c)-\lambda(1+f)\big]=0 .
\]
For any \(c,\lambda\) near \(c_0,\lambda_0\), \(\Phi(0,c,\lambda)=0\), because the support of a ball's Santaló region is constant. By (1), the derivative in \(f\) at the base is \(\mathcal K/a_1-\lambda_0 I\) on \(E\). It is invertible: \(\mathcal K\) has smooth kernel, hence is compact, and every eigenmode of degree \(\ell\ge3\) has \(a_\ell/a_1<a_2/a_1=\lambda_0\). Harmonic completeness in \(L^2\) gives injectivity on \(E\), and the Fredholm alternative gives invertibility there in the uniform norm. The implicit function theorem shows \(f=0\) is the only small solution. In fact continuity of the derivative and its bounded inverse give, in a smaller neighborhood, \(\|f\|_\infty\le C\|\Phi(f,c,\lambda)\|_\infty\). Since the projection kills every linear \(z\cdot u\), this bounds \(\|f\|_\infty\) by a constant times \(\inf_z\|h_{A_c(K)}-\lambda h_K-z\cdot u\|_\infty\) in the normalized coordinates.

To cover every level with its homothety factor in a compact \(I\), one must check the threshold condition for the implicit function theorem. Suppose \(K_i\to B\) and \(A_{c_i}(K_i)\) is homothetic with \(\lambda_i\to\lambda_0\in I\). Choose \(\epsilon_i\downarrow0\) with \(B_{1-\epsilon_i}\subset K_i\subset B_{1+\epsilon_i}\). For each fixed \(0<R<1\), if \(c_i\ge V_{B_{1-\epsilon_i}}(R e_1)\) then \(A_{c_i}\supset B_R\); if \(c_i\le V_{B_{1+\epsilon_i}}(R e_1)\) then \(A_{c_i}\subset B_R\). Both follow by monotonicity of the polar volume under body inclusion; the outer comparison holds on all of \(\operatorname{int}K_i\). Comparing widths of \(A_{c_i}\) to \(2\lambda_i(1\pm\epsilon_i)\) and taking \(R\) respectively above and below \(\lambda_0\) forces \(c_i\to V_B(\lambda_0 e_1)\). The local implicit theorem therefore applies after normalization and gives the near-ball claim for compact factor intervals \(I\subset(0,1)\). Section 4 covers the factors tending to zero.

## 3. No accumulation of homothetic levels

Write \(s\) for the Santaló point and \(c_{\min}=V_K(s)\). If \(c\downarrow c_{\min}\), Taylor expansion and positive definite Hessian give
\[
 \frac{A_c(K)-s}{\sqrt{2(c-c_{\min})}}
 \longrightarrow \{y:y^T D^2V_K(s)y\le1\}
\]
in Hausdorff distance (properness first confines the regions to a neighborhood of \(s\)). If such levels are positive homothets along a sequence, convergence of volumes fixes the limiting positive scale of the normalized copies of \(K\); translations are then bounded and can be subsequenced. The limit makes \(K\) an ellipsoid. This excludes all sufficiently contracted levels for each nonellipsoid.

For any \(c>c_{\min}\), the support \(h_{A_c(K)}(u)\) for fixed \(u\) is real analytic in \(c\) by the same bordered system as above, now everywhere valid by \(D^2V_K\succ0\). Determine analytic \(\lambda(c)\) by the width ratio in one fixed direction, and analytic \(z_i(c)\) by coordinate support differences \(h_{A_c(K)}(e_i)-\lambda(c)h_K(e_i)\). At a homothetic level these are the actual coefficients. If homothetic levels accumulate inside \((c_{\min},\infty)\), then for each direction the analytic support identity holds at all \(c>c_{\min}\), which forces an ellipsoid by the preceding limit.

Finally suppose \(c_j\to\infty\) with \(A_{c_j}(K)\) homothetic. Even a single such level forces analytic \(C^2_+\) support by §1. The regions converge to \(K\) (an increasing exhaustion of its interior, whose closure is \(K\)). Write
\(A_{c_j}=(1-\varepsilon_j)K+\varepsilon_j y_j\), \(\varepsilon_j\downarrow0\) after subsequencing, where \(y_j\in\operatorname{int}K\) by strict containment and the respective support inequalities. Take \(y_j\to y\in K\). For any unit normal \(n\), let \(p=h(n)n+\nabla h(n)\) and \(Q_n=\nabla^2 h(n)+h(n)I\succ0\) on \(n^\perp\), \(f_K(n)=\det Q_n\). At the corresponding point \(x_j=p-\varepsilon_j(p-y_j)\in\partial A_{c_j}\) the polar volume is \(c_j\). Write \(a=h(n)-y\cdot n\ge0\). If \(a>0\), the support formula with \(n'\) in the tangent chart at \(n\), rescaling \(\xi=\sqrt{\varepsilon_j}\eta\), gives
\[
 c_j\varepsilon_j^{(d+1)/2}\longrightarrow
 \frac1d\int_{\mathbf R^{d-1}}(a+\tfrac12\eta^TQ_n\eta)^{-d}\,d\eta
 = k_d f_K(n)^{-1/2}a^{-(d+1)/2}.
 \tag{2}
\]
Indeed \(h(n')-p\cdot n'\) has its only zero at \(n\), with quadratic Hessian \(Q_n\). In a fixed small chart the full denominator is bounded below by \(c_n|\xi|^2+\varepsilon_j a/2\), after reducing chart size and increasing \(j\); off that chart it is uniformly positive. This justifies dominated convergence. If \(a=0\), Fatou applied in the same chart shows that the rescaled integral tends to infinity, since \((\eta^TQ_n\eta/2)^{-d}\) is nonintegrable near zero. There is a direction with \(a>0\) by positive width, giving a positive finite common limit in (2). Therefore \(a>0\) in every direction and \(f_K(n)(h(n)-y\cdot n)^{d+1}\) is constant. This is [Petty's criterion for an ellipsoid, recalled in Stancu Lemma 2.6](https://doi.org/10.4153/CMB-2009-049-0) applied after translation by \(y\).

An infinite collection of distinct thresholds must accumulate in the interior or at an endpoint, all now excluded for nonellipsoids. Ellipsoids have all levels homothetic by covariance and the ball case.

## 4. A dimension-only bound at the collapsing endpoint

### The normalized analytic chart

For a continuous support parameter \(h\) sufficiently close to 1 in the uniform norm, the integral \(V_h(x)=d^{-1}\int(h(n)-x\cdot n)^{-d}\,d\sigma(n)\) is analytic in \(h,x\) near the ball parameter and \(x=0\). Its local minimum \(s(h)\) is analytic by \(\nabla V_h(s(h))=0\) and positive definite Hessian. For actual bodies this is their Santaló point by strict convexity. Put \(c(h,t)=V_h(s(h))+t^2/2\), and use the analytic normalized barrier
\[
 U(h,t,y)=2\int_0^1(1-\theta)y^T D^2V_h(s(h)+\theta t y)y\,d\theta.
\]
For \(t>0\) it equals \(2[V_h(s(h)+ty)-V_h(s(h))]/t^2\); at \(t=0\) it is the positive quadratic \(y^T D^2V_h(s(h))y\). Let \(G(h,t)\) be the support of the sublevel \(U\le1\) near the fixed ball of radius \(m_0\) given by \(D^2V_1(0)=m_0^{-2}I\). It is analytic in \(h,t\), by solving the same bordered gradient-and-level equations in the space of continuous direction-indexed support points as in §1. At the base the tangent Hessian is positive definite, and the gradients are positive multiples of the direction. At actual \(h=h_K\), \(t>0\), the solution is the true support of \((A_{c(h,t)}(K)-s(h))/t\), by convexity and the outward gradient.

Normalize \(h=1+f\) with \(f\) in the complement \(E\) of harmonics of degrees 0,1,2, using the small affine normalization of §2, and let \(P_E\) denote the bounded projection. If the level is homothetic, set \(m=\lambda/t\); the projected equation is
\[
 P_E[G(1+f,t)-m(1+f)]=0.
\]
For \(f=0\) the equation holds for all small \(t\) and all \(m\) near \(m_0\). At \(t=0\) the normalized output is a centered ellipsoid; its support is \(\sqrt{u^T[D^2V_h(s(h))]^{-1}u}\), so its first derivative at \(h=1\) is quadratic on the sphere and is killed by \(P_E\). Hence the derivative of the projected equation in \(f\) at \((0,0,m_0)\) is \(-m_0 I_E\). The implicit function theorem forces \(f=0\) whenever \(h,t,m\) are sufficiently close to these data. For actual homothetic examples tending to \(h=1,t=0\), the width ratio of the normalized output to \(K\) is \(m\to m_0\), so this condition is automatic.

### Compactness makes the bound uniform over all bodies

If the theorem were false in dimension \(d\), take nonellipsoids \(K_j\) with homothetic factors \(\lambda_j\downarrow0\). By John's ellipsoid theorem put \(B\subset K_j\subset dB\), preserving \(\lambda_j\), and subsequence to a Hausdorff limit \(K_\infty\). Their Santaló points \(s_j\) stay uniformly away from the boundary. Indeed \(V_{K_j}(s_j)\le V_{K_j}(0)\le |B|\), whereas for \(x\in\operatorname{int}K_j\) the polar contains \(B_{1/(2d)}\) and an apex at distance at least \(1/\operatorname{dist}(x,\partial K_j)\) along a supporting normal of a nearest boundary point. The cone over the equatorial disk in the small ball therefore bounds the polar volume below by a dimension-dependent positive constant divided by \(\operatorname{dist}(x,\partial K_j)\). Any subsequential limit of \(s_j\) is interior to \(K_\infty\). On a neighborhood of that limit the volume functions converge with their derivatives by the support integrals and uniform denominator bound; consequently the limit of their unique critical points is the Santaló point \(s_\infty\) of \(K_\infty\).

Each homothetic region \(A_{c_j}(K_j)\) has diameter \(O_d(\lambda_j)\) and contains \(s_j\). Hence \(t_j=\sqrt{2(c_j-V_{K_j}(s_j))}\to0\) by the uniform Taylor bound near \(s_j\). Positive definite Hessians converge there to \(D^2V_{K_\infty}(s_\infty)\), so the regions \((A_{c_j}(K_j)-s_j)/t_j\) converge in Hausdorff distance to its unit quadratic ellipsoid. More explicitly, uniform positive Hessian bounds and Taylor on the original shrinking regions bound the rescaled points uniformly, and on bounded rescaled sets their defining inequalities converge uniformly to the quadratic inequality; every strictly interior point of the limiting ellipsoid eventually belongs. On the other hand the normalized regions are translates of \((\lambda_j/t_j)K_j\); volume convergence bounds these ratios away from zero and infinity and gives their positive limit, while translations can be subsequenced. Thus \(K_\infty\) is an ellipsoid.

Apply one fixed affine transformation sending \(K_\infty\) to \(B\). The transformed \(K_j\) tend to \(B\), and the \(t_j\) still tend to zero (the volume thresholds scale by the reciprocal determinant); the same is true after the small affine normalization of §2. The collapsed-endpoint implicit theorem then forces the \(K_j\) to be ellipsoids for all sufficiently large \(j\), a contradiction. This proves existence of the dimension-only lower cutoff \(\lambda_d\). For the final uniform near-ball statement, factors below this cutoff are already covered, and the remaining compact factor interval is covered by §2.
