# Exact ellipsoid-versus-ball approximation for all superaffine Gauss curvature powers

This companion to the [classical Firey \(K\)-flow proof](rogers-firey-ellipsoid-sphere-rate-dichotomy.md) uses the same shape analysis, not a new open-problem count. The convergence theorem it takes as input is already known: [Andrews–Guan–Ni, Adv. Math. 299 (2016), Eq. (3.7) and Theorem 6.2](https://maths-people.anu.edu.au/~andrews/GCF-alpha.pdf) give smooth normalized soliton convergence, and [Brendle–Choi–Daskalopoulos, Acta Math. 219 (2017), Theorem 1 and §5](https://archive.intlpress.com/site/pub/files/_fulltext/journals/acta/2017/0219/0001/ACTA-2017-0219-0001-a001.pdf) give the round limit in the superaffine range. For curves in the plane use [Andrews, JAMS 16 (2003), Theorems 1.1, 1.3–1.5](https://doi.org/10.1090/S0894-0347-02-00415-0) (the constant factor in the speed is only a time change).

Let \(d\ge2\) and fix \(\alpha>1/(d+1)\). For a smooth uniformly convex hypersurface evolving inward by \(K^\alpha\), measure its best Hausdorff ball and ellipsoid errors \(b,e\) after unit-ball-volume scaling and Steiner centering in volume time \(\tau=\log(r(0)/r(t))\). With
\[
 \lambda=\alpha(d+1)-1>0,\qquad a=e^{-\lambda\tau},
\]
the limit \(e^{\lambda\tau}P_2(h-1)=Y+o(1)\) exists, where \(Y(x)=x^\top Mx\), \(\operatorname{tr}M=0\). If \(M\ne0\), put \(D=\lambda_{\max}(M)-\lambda_{\min}(M)\). Then
\[
 b\sim \frac D2 a,\qquad
 e\sim \frac{\alpha^2(d+1)^2-1}{16[1+\alpha(d+7)]}\,D^2a^2,
 \qquad
 \frac e{b^2}\longrightarrow
 \frac{\alpha^2(d+1)^2-1}{4[1+\alpha(d+7)]}.
\]
If \(M=0\), \(e\asymp b\) with the same eventual two-sided inequality as in the classical case; the strict speed improvement is open dense, and nonspherical invariant examples have \(e=b>0\) along the flow. Equal-volume approximants preserve the dichotomy of rates, not necessarily the displayed constants. No uniform limit is asserted as \(\alpha\) tends to the affine-normal exponent \(1/(d+1)\), where \(\lambda=0\) and normalized ellipsoids are stationary.

### Volume time and scalar normalization

Put \(n=d-1\), \(\gamma=1+n\alpha\), and denote normalized spherical average by a bar. The area formula for the Gauss map gives \(V'(t)=-\int K^{\alpha-1}\,d\sigma\), where \(d\sigma\) is spherical area. With \(h\) the rescaled support function and \(A(h)=\nabla^2h+hI\),
\[
 r'(t)=-r(t)^{1-\gamma}m(v),\quad
 m(v)=\overline{\det A(h)^{1-\alpha}},\qquad
 \tau'(t)=r(t)^{-\gamma}m(v).
\]
Consequently the support equation, up to a first harmonic from the moving Steiner center, is
\[
 h'=h-m(v)^{-1}\det A(h)^{-\alpha}.
\]
This is the volume-time normalization of the cited Eq. (3.7). In physical time \(r(t)^\gamma\sim\gamma(T-t)\) since \(m(v)\to1\) by known round convergence; hence \(a\sim[\gamma(T-t)]^{\lambda/\gamma}/r(0)^\lambda\).

Write \(h=1+c(v)+v\) and \(B(v)=A(h)-I\) in the same volume chart on \(P_{\ge2}\) as before. The mean first derivative of \(m\) at zero is \((1-\alpha)\overline{\operatorname{tr}(\nabla^2v+vI)}=0\), since \(Dc(0)=0\). Thus \(m(v)=1+O(\|v\|_{H^s}^2)\). The projected equation is \(v'=L_\alpha v+\Pi R_\alpha(v)\), where
\[
 L_\alpha=\alpha\Delta+1+\alpha(d-1),\quad
 R_\alpha=1-\det(I+B(v))^{-\alpha}/m(v)-\alpha\operatorname{tr}B(v).
\]
The hypothesis \(\alpha>1/(d+1)\) is exactly positivity of the degree-two decay eigenvalue \(\lambda\). The other decay eigenvalues are \(\Lambda_l=\alpha(l(l+d-2)-d+1)-1\); here \(\Lambda_3-2\lambda=1+2\alpha>0\) and \(\Lambda_4-2\lambda=1+\alpha(d+7)>0\).

### Remainder, scattering, and minimax constant

The matrix-local part \(1-\det(I+B)^{-\alpha}-\alpha\operatorname{tr} B\) obeys the same quadratic Sobolev and small \(C^4\) difference bounds (4), (6) and (7) of the classical proof. The new term is \(s(v)g(B(v))\), where \(g(B)=\det(I+B)^{-\alpha}\), \(s(v)=1-1/m(v)\); \(s(v)=O(\|v\|_{H^s}^2)\) here, with the Sobolev index \(s\) distinguished from the scalar function \(s(v)\). This gives (4) for the new term as well. For its low-norm difference bound, write \(z=v-w\) and \(\delta_*=\|v\|_{C^4}+\|w\|_{C^4}\). The mean-value coefficient for \(m(v)-m(w)\) acting on \(\nabla^2z+(z+c(v)-c(w))I\) has constant part \((1-\alpha)I\); this contributes only \((1-\alpha)(d-1)(c(v)-c(w))\), already bounded by \(C\delta_*\|z\|_2\). The remainder coefficient has \(C^2\) norm \(O(\delta_*)\), so two integrations by parts give \(|m(v)-m(w)|\le C\delta_*\|z\|_2\). In the difference
\[
 s(v)(g(B(v))-g(B(w)))+(s(v)-s(w))g(B(w)),
\]
the first term has small \(C^2\) matrix coefficients as in (6), and the second is bounded in \(L^2\) by \(C\delta_*\|z\|_2\). Equations (7) and (8), with \(d\) replaced by \(\lambda\), therefore follow. At arbitrary smooth finite-time profiles, the derivative of \(m\) is still bounded as an \(L^2\) functional by integrating twice against its smooth coefficient; this is just another bounded rank-one term in the adjoint density proof of global genericity. For symmetry the first allowed degree is again four, with a positive gap and the same nonzero small-amplitude degree-four coefficient argument.

Finally the scalar in the Taylor expansion \(m(v)^{-1}\) has no quadratic contribution in the projected equation: \(m(v)-1=O(v^2)\) multiplies the constant plus an order-one perturbation, and the constant part is projected out. Thus the forcing on higher modes at quadratic order is the projection of
\[
 -\tfrac12\{\alpha^2(\operatorname{tr}B_Y)^2+\alpha\operatorname{tr}(B_Y^2)\}.
\]
With the traces computed in the main proof, the degree-four second coefficient is
\[
 -\frac{\alpha^2(d+1)^2+\alpha(d+7)}{2[1+\alpha(d+7)]}\,P_4(Y^2).
\]
The ellipsoid's degree-four coefficient remains \(-P_4(Y^2)/2\). The difference multiplier is \(-[\alpha^2(d+1)^2-1]/\{2[1+\alpha(d+7)]\}\). The strict third-mode gap ensures the same second-order Duhamel expansion with no odd contribution at this order. The best uniform error of approximating \(Y^2\) by a constant plus a quadratic harmonic is exactly \(D^2/8\), as in the main proof, which yields the stated constant. In the zero \(Y\) case the weighted tail estimate (12) with \(\lambda\) in place of \(d\) still shows \(P_2v=o_{C^0}(\|v\|_\infty)\); the Hausdorff comparison, equality for signed-permutation symmetry, and equal-volume rate proofs are unchanged.