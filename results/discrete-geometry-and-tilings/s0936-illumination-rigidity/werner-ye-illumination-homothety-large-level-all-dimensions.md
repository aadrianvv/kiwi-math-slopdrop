# Large-level illumination homothety forces an ellipsoid in every dimension

Let \(K\subset\mathbf R^d\), \(d\ge2\), be a full-dimensional convex body and put
\[
 J_K(x)=|\operatorname{conv}(K\cup\{x\})|-|K|,\qquad K^\delta=\{J_K\le\delta\}.
\]
**Theorem.** If \(K^{\delta_j}\) is a positive homothet of \(K\) for an unbounded sequence \(\delta_j>0\), then \(K\) is an ellipsoid. There is no smoothness hypothesis and the homothety centers may initially vary. Equivalently, for each fixed nonellipsoid there is a threshold \(\delta_*(K)<\infty\) above which no illumination body is homothetic to it.

This is the large-level regime of the illumination arm of [Werner–Ye's generalized homothety conjecture, §4, 2009 preprint/2011 publication](https://arxiv.org/pdf/0911.0642#page=15) and [Horváth–Lángi, Question 1](https://link.springer.com/article/10.1007/s10711-022-00673-y); the general single-level problem remains open. [Stancu's Corollary 3.3](https://doi.org/10.4153/CMB-2009-049-0) and [Werner–Ye's Theorem 4(i)](https://arxiv.org/pdf/0911.0642#page=16) concern sufficiently **small** levels and \(C^2_+\) bodies. [Jerónimo–Castro (2015), Theorem 1](https://ems.press/content/serial-article-files/45535#page=3) treats all levels for strictly convex \(C^1\) planar bodies with common center. **Priority correction.** [Yiqian Zhang's November 2026 preprint, Theorem 1.1](https://arxiv.org/abs/2611.17926), states Petty's polar projection theorem in dimensions \(d\ge3\): \(\Pi K\) proportional to \(K^\circ\) forces an ellipsoid. Equation (2) below is exactly that condition because \(b=h_{\Pi K}\) and \(1/r=h_{K^\circ}\). Thus the large-level conclusion in dimensions \(d\ge3\) is a direct consequence of Zhang's preprint and the elementary leading limit; §§2–4 give an alternative proof from the stronger homothety hypothesis, not a new closure of an outstanding case. Zhang's theorem explicitly does not cover the plane; the planar conclusion here uses the next term of the expansion. For the equivalent homothetic convex hull function formulation, the minimal sublevel is tautological and only the positive-volume excess levels are meant.

## 1. Leading and first correction terms, with no regularity

Choose \(0\in\operatorname{int}K\), let \(S=S_K\) denote surface-area measure, \(h=h_K>0\) the support function, \(r=r_K>0\) the radial function, and \(b(u)=\operatorname{vol}_{d-1}(K|u^\perp)\) the brightness. The positive hinge formula
\[
 J_K(x)=\frac1d\int(x\cdot n-h(n))_+\,dS(n)
 \tag{1}
\]
is the sum of the visible-facet pyramids for polytopes. It passes to all convex bodies by Hausdorff approximation with polytopes, weak convergence of their surface-area measures, and uniform convergence of their support functions. By \(\int n\,dS(n)=0\) and Cauchy's projection formula, \(L(x)=d^{-1}\int(x\cdot n)_+\,dS(n)\) has \(L(tu)=t b(u)/d\) for unit \(u\) and \(t\ge0\). Also \(L-|K|\le J_K\le L\), by \(\int h\,dS=d|K|\). Hence \(\delta^{-1}K^\delta\) converges in Hausdorff distance to the centrally symmetric convex body \(D=\{L\le1\}\). If \(K^{\delta_j}=z_j+\mu_j K\), volume convergence gives \(\mu_j/\delta_j\to(|D|/|K|)^{1/d}>0\), and \(z_j/\delta_j\) is bounded since \(0\in K\). A subsequential limit makes \(D\) a positive homothet of \(K\); hence \(K\) is centrally symmetric.

Recenter \(K\) at its symmetry center. Now \(J_K\) is even and every \(z_j=0\) by uniqueness of the center; the same large-level limit gives
\[
 r(u)b(u)/d=C\quad\text{for all unit }u,\qquad C>0 .
 \tag{2}
\]
The boundary of \(K^\delta\) is its level set \(J_K=\delta\) for \(\delta>0\): \(J_K\) is continuous and coercive, and increases strictly on each ray once it is positive by \((qa-h)_+\ge q(a-h)_+\) for \(q\ge1,\ h>0\). Pairing \(n\) and \(-n\) in (1), we have exactly
\[
 J_K(t r(u)u)=tC-|K|/2+E_t(u),\qquad
 E_t(u)=\frac1{2d}\int(h(n)-t r(u)|u\cdot n|)_+\,dS(n).
 \tag{3}
\]
In particular, \(E_{\mu_j}\) is constant in \(u\), and \(\mu_j\to\infty\).

Write \(\mathcal R g(u)=\int_{S^{d-1}\cap u^\perp}g(n)\,d\sigma_{u^\perp}(n)\) for the spherical equator (Funk) transform, with unnormalized equatorial measure, extended by self-adjoint duality to measures and distributions; \(\sigma\) denotes surface measure on the sphere. The first weak correction is
\[
 tE_t\,d\sigma\ \longrightarrow\ \frac{1}{2d\,r}\,\mathcal R(h^2 S).
 \tag{4}
\]
For a continuous test \(\varphi\), use Fubini, then for a fixed \(n\) write \(u=s n+\sqrt{1-s^2}\,\omega\), \(\omega\in S^{d-1}\cap n^\perp\). The spherical element is \((1-s^2)^{(d-3)/2}ds\,d\sigma_{n^\perp}(\omega)\). The positive part is supported on \(|s|\le \max h/(t\min r)\). Substituting \(s=y/t\) gives the inner limit \(\int_{n^\perp\cap S^{d-1}}\varphi(\omega)h(n)^2/r(\omega)\,d\sigma_{n^\perp}(\omega)\), because \(\int_\mathbf R(h-r|y|)_+\,dy=h^2/r\). Dominated convergence holds uniformly in the integration variables with the fixed compact \(y\)-interval and continuous bounded data. This proves (4), including atoms or singular curvature measures. Since \(tE_t\) is constant on the indicated sequence, its nonzero limit has constant sphere density. Equivalently,
\[
 \mathcal R(h^2S)=c\,r\,d\sigma,\qquad c>0 .
 \tag{5}
\]

In dimension two, (5) immediately gives \(h^3\,dS\) proportional to angle measure: \(\mathcal R\) is the sum of two rotations by \(\pm\pi/2\), \(S\) is even, and (2) reads \(r(u)h(Ru)=C\) for rotation \(R\) by \(\pi/2\). Hence \(h+h''=a h^{-3}\) in distributions, and its continuous right side makes \(h\) \(C^2\). The positive solutions are elliptical supports: given \(h(0),h'(0)\) pick \(M\succ0\) with \(M_{11}=h(0)^2\), \(M_{12}=h(0)h'(0)\), and \(\det M=a\). The support \(\sqrt{u^T M u}\) solves the same ODE with those data by differentiation and agrees with \(h\) by uniqueness. The remaining proof handles \(d\ge3\).

## 2. The harmonic formulas needed below

Put \(m=(d-3)/2\), \(\omega_{d-2}=|S^{d-2}|\). For even \(N=2k-2\ge0\), define \(T_N\) on smooth functions by taking the \(N\)th derivative at \(s=0\) of
\[
 (1-s^2)^m\int_{u^\perp\cap S^{d-1}} g(su+\sqrt{1-s^2}\,\omega)\,d\sigma_{u^\perp}(\omega).
\]
Thus \(T_0=\mathcal R\). Also let \(\mathcal C_p g(u)=\int|u\cdot n|^p g(n)\,d\sigma(n)\) for \(p>-1\). On a spherical harmonic of degree \(\ell\), the slice averaging multiplier before differentiation is \(\omega_{d-2}(1-s^2)^m P_\ell^{(m,m)}(s)/P_\ell^{(m,m)}(1)\). This is the zonal harmonic (Funk–Hecke) formula; the Jacobi polynomial is the rotation-invariant harmonic about \(u\), normalized to be 1 at \(u\).

For even degree \(\ell=2j\), the Rodrigues identity makes the normalized factor
\[
 (1-s^2)^m\frac{P_\ell^{(m,m)}(s)}{P_\ell^{(m,m)}(1)}
 =\frac{(-1)^\ell\Gamma(m+1)}{2^\ell\Gamma(\ell+m+1)}
   \frac{d^\ell}{ds^\ell}(1-s^2)^{\ell+m}.
\]
Taking \(N\) derivatives, using the coefficient of \(s^{2j+2k-2}\), and then the gamma duplication identity shows that the multiplier of \(T_{2k-2}\) equals
\[
 \frac{\omega_{d-2}\Gamma(m+1)2^{2k-2}}{\sqrt\pi}\,
 (-1)^{j+k-1}\frac{\Gamma(j+k-\tfrac12)}{\Gamma(j+m-k+2)} .
 \tag{6}
\]
Here the reciprocal gamma function is zero at its nonpositive integer zeros. For \(\mathcal C_p\), multiply the Rodrigues expression by \(|s|^p\) and integrate from \(-1\) to \(1\), initially with \(\operatorname{Re}p>2j-1\). Integration by parts \(2j\) times is legitimate there, and the remaining integral is the beta integral with parameters \((p-2j+1)/2\) and \(2j+m+1\). Gamma duplication reduces the eigenvalue to
\[
 \omega_{d-2}\Gamma(m+1)\sqrt\pi\,2^{-p}\Gamma(p+1)
 \left[\Gamma(1+p/2-j)\Gamma(j+(p+d)/2)\right]^{-1}.
 \tag{7}
\]
Both expressions for the multiplier are holomorphic for \(\operatorname{Re}p>-1\), so this holds there by continuation. In particular for positive odd integral \(p\), reflection makes (7) a nonzero constant depending only on \(p,d\), times \((-1)^j\Gamma(j-p/2)/\Gamma(j+(p+d)/2)\).

By (6) with \(k=1\) and (7) with \(p=1\), gamma ratios and finitely many low modes show that \(\mathcal R,\mathcal C_1\) are Sobolev isomorphisms on the antipodally even spaces gaining respectively \((d-2)/2,(d+2)/2\) derivatives. The brightness is \(b=\tfrac12\mathcal C_1 S\), interpreting \(S\) as a distribution with reference measure \(\sigma\) when necessary.

## 3. The first correction forces smooth positive curvature

We derive this from (2) and (5), not from regularity assumed on \(K\). The positive measure \(S\) is even. For any even \(S\in H^s\), we have \(b\in H^{s+(d+2)/2}\). The positive function \(b\), bounded away from zero, has \(b^{-1}\in H^q\) for every nonnegative integer \(q\le s+(d+2)/2\) by the standard integer Sobolev composition estimate for \(H^q\cap L^\infty\). One can obtain that estimate from the ordinary chain rule and the Gagliardo–Nirenberg bounds on \(D^a b\) in \(L^{2q/a}\), then use smooth positive approximations. Thus by (2), (5) and the Funk inverse,
\[
 h^2S\in H^{\,q-(d-2)/2},\qquad q=\lfloor s+(d+2)/2\rfloor,
 \tag{8}
\]
which gains at least one derivative over \(s\) whenever \(q\ge0\).

For negative Sobolev exponent, division by \(h^2\) does not lose this gain, using positivity rather than a rough multiplier bound. If \(0\le \alpha\le A\beta\) are finite measures and \(a>0\), then \(\|\alpha\|_{H^{-a}}\le A\|\beta\|_{H^{-a}}\). In fact the squared norm is the integral against \(\alpha\otimes\alpha\) of the nonnegative Bessel kernel \((I-\Delta_{S^{d-1}})^{-a}\); use its Laplace integral of positive heat kernels and spectral expansion, valid for measures with possibly infinite norm. Apply with \(\alpha=S,\beta=h^2 S,A=(\min h)^{-2}\). Start at \(s=-d/2\), valid for every finite measure on the \((d-1)\)-sphere by Sobolev embedding and duality, so \(q\ge1\). Iterating (8) reaches \(h^2S\in L^2\) and hence \(S=f\,d\sigma\) with \(f\in L^2\), since \(h\) is bounded away from zero. Now \(s=0\) in (8) gives \(h^2 f\in H^1\) (in fact at least \(H^{3/2}\)), and \(h^{-2}\) is Lipschitz, so \(f\in H^1\).

At this point the homogeneous extension of \(b\) has classical Hessian at unit \(u\) with tangent quadratic form
\[
 D^2 b(u)[v,v]=\int_{u^\perp\cap S^{d-1}}(v\cdot n)^2 f(n)\,d\sigma_{u^\perp}(n).
 \tag{9}
\]
For smooth \(f\) differentiate \(b(x)=\frac12\int |x\cdot n| f(n)d\sigma(n)\) twice (the second derivative of absolute value is \(2\delta_0\)). For \(f\in H^1\) take smooth nonnegative approximations in \(H^1\), for example the spherical heat regularization. The equator trace bound \(H^1(S^{d-1})\to L^2(S^{d-2})\) holds with the same constant for every equator by rotation. Thus the traces and Hessians converge uniformly in the equator and unit tangent directions in their respective norms; the functions and their first derivatives converge uniformly by the integral formulas. This proves (9) as a continuous classical form, with nonnegative trace densities. The same trace continuity applies to \(h^2 f\in H^1\); its trace is \(h^2\) times the trace of \(f\), by approximating \(f\) in \(H^1\) and using the Lipschitz multiplier. Equation (5) thus holds pointwise in \(u\). In particular the trace of \(f\) has positive mass on every equator. For any nonzero \(v\in u^\perp\), the zeros of \(v\cdot n\) have equatorial measure zero; hence (9) is positive definite on \(u^\perp\).

By (2), \(b/(dC)=1/r\) is the support function of \(K^\circ\), which now has \(C^2\) support and positive definite support Hessian. Polarity preserves this property, and also preserves any \(C^{k,\alpha}\) support regularity in this positive definite class for integer \(k\ge2,\ 0<\alpha<1\). For clarity, if \(H\) is the positive support of the initial body, the inverse Gauss map is \(X(n)=H(n)n+\nabla H(n)\); its tangent derivative is the positive definite support Hessian. The radial projection \(n\mapsto X(n)/|X(n)|=v\) is a diffeomorphism of class \(C^{k-1,\alpha}\), since projection of \(n^\perp\) to \(v^\perp\) is invertible when \(n\cdot v>0\), and each ray has a unique boundary point with a unique outer normal. The polar support point at \(v\) is \(n/H(n)\). It is \(C^{k-1,\alpha}\) in \(v\) and has an injective tangent derivative; it is the spherical gradient plus radial component of the polar support. Thus this support is \(C^{k,\alpha}\) with positive definite support Hessian. The same argument with continuous second derivatives gives the initial \(C^2\) step.

Finally take any integer \(s\ge1\) for which \(f\in H^s\). The actual gain for \(b\) gives \(b\in H^{s+(d+2)/2}\subset C^{s+1,\alpha}\) for \(\alpha<1/2\), in sphere dimension \(d-1\). Polarity gives \(h\in C^{s+1,\alpha}\), so multiplication by \(h^{-2}\) is bounded in \(H^{s+1}\) by the Leibniz rule. Using (8) yields \(f\in H^{s+1}\). Induction makes \(h,r,f\) smooth. As \(K\) is now \(C^2_+\), \(f=\det(\nabla^2 h+hI)>0\) is its curvature density.

## 4. All radial jets agree, and determine the curvature

For fixed \(u\) put \(H_u(s)=\int(r(u)u\cdot n-s h(n))_+ f(n)\,d\sigma(n)\). This is \(C^\infty\) near \(s=0\) because the zero surface at \(s=0\) is a transverse equator; use \(u\cdot n\) as transverse coordinate and the smooth implicit function theorem for the moving endpoint of the positive integral. For \(s>0\) it equals \(d s J_K(r(u)u/s)\). At \(s=1/\mu_j\) it is therefore independent of \(u\). For two fixed directions their smooth difference has zeros accumulating at \(0\), so every derivative at \(0\) is zero by Taylor's theorem. For each even \(N\ge0\), the common derivative of order \(N+2\) gives
\[
 T_N(h^{N+2}f)(u)=a_N\,r(u)^{N+1}.
 \tag{10}
\]
Indeed two derivatives of the hinge give \(h^2\delta(r(u)u\cdot n-s h(n))\); the next \(N\) derivatives insert \((-1)^N h^N\delta^{(N)}\). At \(s=0\), scaling supplies \(r(u)^{-N-1}\) and signed differentiation of the spherical slice supplies the cancelling \((-1)^N\). The distributions are evaluated only across the transverse horizon, so the resulting derivatives agree with the classical ones above.

If \(d\) is odd, take \(N=d-1\) in (10). The denominator in (6) becomes \(\Gamma(j)\). Consequently \(T_N\) kills constants and no other even harmonic, so integrating (10) gives \(a_N=0\) and \(h^{d+1}f\) is constant.

If \(d\) is even, take each positive odd integer \(p\) and \(N=d+p-1\). By (6), the multiplier of \(T_N\) equals a nonzero constant times \((-1)^j\Gamma(j+(d+p)/2)/\Gamma(j-p/2)\). By (7), this is inverse up to a nonzero scalar to the multiplier of \(\mathcal C_p\). Thus (10) gives a positive constant \(A_p\), independent of \(u\), with
\[
 h(u)^{d+p+1} f(u)
 = A_p\,\mathcal C_p(r^{d+p})(u)
 = A_p(d+p)\int_K |u\cdot x|^p\,dx.
 \tag{11}
\]
The second equality is polar integration. In each fixed direction \(u\) the slice of \(K\) at depth \(a\downarrow0\) below its top support plane has \((d-1)\)-volume asymptotic to \(2^{(d-1)/2}|B_2^{d-1}|\sqrt{f(u)}\,a^{(d-1)/2}\), by the quadratic tangent graph at its unique positive-curvature support point. Symmetry gives identical bottom slices. Substitute \(a=h(u)y/p\) in the top-half moment; \((1-y/p)^p\le e^{-y}\), and depths bounded away from zero contribute exponentially less. Dominated convergence yields
\[
 \int_K |u\cdot x|^p dx
 \sim c_d\,p^{-(d+1)/2}\,h(u)^{p+(d+1)/2}\sqrt{f(u)}
 \qquad(p\to\infty)
\]
with \(c_d>0\) independent of \(u\). Take the ratio of (11) in any two directions and cancel the \(p\)-dependent powers of \(h\). The limit proves \(h^{(d+1)/2}\sqrt f\), and hence \(h^{d+1} f\), is constant here as well.

The constant is positive. By [Petty's constant centroaffine curvature criterion, as recalled in Stancu Lemma 2.6](https://doi.org/10.4153/CMB-2009-049-0), a \(C^2_+\) convex body with this property is an ellipsoid. Conversely, all positive illumination levels of an ellipsoid are homothetic, by rotation invariance for a ball and affine covariance of the defining hull-volume functional.
