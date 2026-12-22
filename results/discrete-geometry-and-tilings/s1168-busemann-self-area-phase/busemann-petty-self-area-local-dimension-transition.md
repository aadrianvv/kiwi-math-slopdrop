# Busemann–Hausdorff self-area: the local dimension transition at ellipsoids

Research draft, December 18, 2026. Let \(K=-K\subset\mathbb R^d\) be a convex body and equip \(\mathbb R^d\) with its norm. Write \(\kappa_j\) for Euclidean unit-ball volume. The \((d-1)\)-dimensional Hausdorff measure of the norm-unit sphere equals
\[
 \mathcal A(K)=\kappa_{d-1}\int_{S^{d-1}}\frac{dS_K(u)}{|K\cap u^\perp|_{d-1}},
 \tag{1}
\]
with the standard Euclidean-normalized Hausdorff convention and Euclidean area measure \(S_K\). This functional is invariant under every invertible linear map: the corresponding normed spaces are isometric.

**Theorem.** In dimension \(3\), every ellipsoid is a saddle even along smooth, positively curved, origin-symmetric bodies: there are arbitrarily close such bodies with \(\mathcal A(K)<4\pi\) and others with \(\mathcal A(K)>4\pi\). The Hessian at an ellipsoid, modulo linear changes, has exactly the degree-six spherical harmonics as its negative eigenspace at the ball, of dimension \(13\).

In every fixed \(d\ge4\), ellipsoids are strictly locally minimizing without any boundary regularity. More precisely there are \(c_d,\epsilon_d>0\) such that, whenever \(D(K)-1\le\epsilon_d\),
\[
 \mathcal A(K)-d\kappa_d\ \ge\ c_d\big(D(K)-1\big)^{(d+1)/2}.
 \tag{2}
\]
Here \(D(K)=\inf\{b:E\subset K\subset bE,\ E\text{ an origin-centered ellipsoid}\}\). Equality \(\mathcal A(K)=d\kappa_d\) in this neighborhood is possible only for ellipsoids. The exponent is sharp: for all sufficiently small \(s>0\), there are \(K_s\) with \(D(K_s)-1\asymp_d s\) and \(\mathcal A(K_s)-d\kappa_d=O_d(s^{(d+1)/2})\).

**Exact scope and prior.** The literal [1956 Busemann–Petty Problem 7, pp.91–92](https://journals.msp.org/mscand/article/download/2869/2868/2900#page=4) asks to minimize (1) (without its immaterial factor \(\kappa_{d-1}\)). It gives the regular affine hexagon in \(d=2\) and treats the distinct maximization problem. [Mustafaev 2006, pp.1–2 and Theorem 5.7](https://emis.de/ft/14341#page=2) credits Thompson with the ellipsoid conjecture for \(d>3\), gives general nonsharp lower bounds and proves the conjectured bound under an isoperimetrix-volume condition. Thompson’s *Minkowski Geometry* (1996), §7.4, gives the same \(4\pi\) value for the ball and rhombic dodecahedron; that does not give a shape with smaller value. The argument here is the Hausdorff-local sign/stability statement and the three-dimensional strict saddle; it does not identify the global minimum in any \(d\ge3\), nor refute the \(d>3\) global conjecture. Schneider’s [2001 paper](https://www2.math.ethz.ch/EMIS/journals/BAG/vol.42/no.1/b42h1rsc.pdf), §§2–3, gives the normalization of (1) and studies local integral-geometric/Crofton properties, a different property. The fifth/eighth Busemann–Petty equations (e.g. [2021 paper](https://www.sciencedirect.com/science/article/pii/S0001870821003595)) and Holmes–Thompson self-area are different. Targeted searches of this literature and recent preprint indexes found no same Hessian, local classification or \(3\)D strict-lowering perturbation.

## 1. A weak quadratic expansion, uniform over Hausdorff-near convex bodies

Put \(m=d-1\), let \(\sigma\) be unnormalized area measure of \(S^m\), let \(R\) be the probability-average Funk transform over each great equator, and write the radial function as \(\rho=1+f\). Norms below refer to this sphere. We will show
\[
\begin{split}
 \mathcal A(K)-|S^m|
 &= Q_m(f)+o_\delta(1)\|f\|_{H^1}^2,\qquad \delta=\|f\|_\infty,\\
 Q_m(f)&=\int_{S^m}\left[\frac12|\nabla f|^2+
          m\langle\nabla f,\nabla Rf\rangle-m^2fRf+m^2(Rf)^2\right]\,d\sigma ,
 \tag{3}
\end{split}
\]
where \(o_\delta(1)\to0\) uniformly among convex \(K\) as \(\delta\downarrow0\).

First assume the polar \(K^\circ\) has smooth positive-curvature support function \(h=1/\rho\). Since \(h\) and the body \(K^\circ\) are within \(O_d(\delta)\) of the unit sphere and ball, the support point \(h(u)u+\nabla h(u)\) has norm at most \(1+O_d(\delta)\) and \(h(u)\ge1-O_d(\delta)\). Hence \(\|\nabla h\|_\infty+\|\nabla f\|_\infty\le C_d\sqrt\delta\).

The outer unit normal of the radial parametrization \(u\mapsto\rho(u)u\) is
\[
 \nu(u)=\frac{\rho u-\nabla\rho}{|\rho u-\nabla\rho|}
       =\frac{h u+\nabla h}{|h u+\nabla h|}.
\]
Interpolate with \(h_t=1-t+th\), \(p_t=h_t u+t\nabla h\), \(\nu_t=p_t/|p_t|\), for \(0\le t\le1\). The map \(p_t\) is the support point map of \((1-t)B+tK^\circ\), whose differential on \(u^\perp\) is \(\nabla^2 h_t+h_t I\succeq (1-t)I\). Its radial projection is bijective to the sphere for \(t<1\), because every boundary point has a unique normal and every radial half-line meets the boundary exactly once. The \(m\)-Jacobian of radial projection on \(u^\perp\) is \(h_t/|p_t|^{m+1}\), since projection along the target radius contributes the cosine \(h_t/|p_t|\). Thus \((\nu_t)_\#\sigma=w_t\sigma\) with
\[
 0\le w_t\le C_d(1-t)^{-m},\qquad \int w_t\,d\sigma=|S^m|.
\]
The angle between \(p_t\) and \(u\) is \(\arctan(t|\nabla h|/h_t)\) in their fixed two-plane, so \(|\partial_t\nu_t|\le C_d|\nabla f|\). Fix \(p\in(m,2m)\). Hölder, using the total mass and \(L^\infty\) bound for \(w_t\), gives
\[
 \|g\circ\nu_t\|_2\le C_{d,p}(1-t)^{-m/p}\|g\|_{L^p}.
\]
For every smooth \(a\) integrate the derivative of \(Ra(\nu_t)\), apply Cauchy–Schwarz with \(|\nabla f|\), and integrate the finite \(\int_0^1(1-t)^{-m/p}dt\). The result is
\[
 \int|Ra(\nu)-Ra(u)|\,d\sigma
 \ \le C_{d,p}\|\nabla f\|_2\|\nabla Ra\|_{L^p}.
 \tag{4}
\]

The normalized Funk multiplier at degree \(2j\) is
\[
 r_{2j}=(-1)^j\frac{1\cdot3\cdots(2j-1)}{m(m+2)\cdots(m+2j-2)},\qquad r_0=1,
 \tag{5}
\]
and the odd ones vanish. This follows by applying the rotationally equivariant transform to the zonal harmonics at their pole: it is the Gegenbauer polynomial of parameter \((m-1)/2\) evaluated at 0 and divided by its value at 1; the standard generating function gives (5). The product or Stirling gives \(|r_{2j}|\le C_m(1+j)^{-(m-1)/2}\). Thus \(R:H^1\to H^{(m+1)/2}\) is bounded (see also [Quellmalz, §3.2](https://page.math.tu-berlin.de/~quellm/paper/Dissertation_Quellmalz_Michael.pdf#page=62)). Since \(p<2m\), choose \(s<(m+1)/2\) with \(s>1+m(1/2-1/p)\). Sobolev embedding \(H^s\subset W^{1,p}\) and the spectral truncation give
\[
 \|R(1-P_{\le N})\|_{H^1\to W^{1,p}}\ \longrightarrow\ 0.
 \tag{6}
\]
Consequently (4) gives a bound \(C_d\|f\|_{H^1}\|a\|_{H^1}\), and an arbitrarily small coefficient if \(a=(1-P_{\le N})f\).

For \(a=P_{\le N}f\), the geodesic displacement \(\exp_u^{-1}\nu\) is \(-\nabla f+O_d(\delta|\nabla f|)\), by the arctangent expression for the radial normal and \(\|\nabla f\|_\infty=O_d(\sqrt\delta)\). Taylor's theorem and \(\|Ra\|_{C^2}\le C_{d,N}\|f\|_2\) therefore give
\[
 \left|\int (Ra(\nu)-Ra(u)+\langle\nabla f,\nabla Ra\rangle)\,d\sigma\right|
 \le C_{d,N}\delta\|f\|_{H^1}^2.
\]
For the higher modes bound the difference by (4), and the gradient pairing by Cauchy–Schwarz and (6). Taking large fixed \(N\) and then small \(\delta\) proves
\[
 \int (Rf(\nu)-Rf(u))\,d\sigma
 =-\int\langle\nabla f,\nabla Rf\rangle d\sigma+o_\delta(1)\|f\|_{H^1}^2.
 \tag{7}
\]

To complete the expansion, write \(g=R((1+f)^m-1)\). The central section formula is \(|K\cap u^\perp|=\kappa_m(1+g(u))\), and the Euclidean radial area element is
\[
 (1+f)^m\sqrt{1+|\nabla f|^2/(1+f)^2}\,d\sigma
 = \big[1+mf+\tbinom m2 f^2+\tfrac12|\nabla f|^2+e\big]d\sigma,
 \quad \|e\|_1\le C_d\delta\|f\|_{H^1}^2.
\]
Combine it with the reciprocal \(1-g(\nu)+g(\nu)^2+O(|g(\nu)|^3)\). In the linear \(-g(\nu)\) term expand
\[
 g=mRf+\tbinom m2 R(f^2)+R e_1,\qquad
 \|e_1\|_{H^1}\le C_d\delta^2\|f\|_{H^1},\quad
 \|e_1\|_1\le C_d\delta\|f\|_2^2.
\]
For \(f^2\), (4) gives an \(O_d(\delta\|f\|_{H^1}^2)\) cost to replace evaluation at \(\nu\) by \(u\), since \(\|f^2\|_{H^1}\le C\delta\|f\|_{H^1}\); for \(e_1\) use (4) plus \(\|Re_1\|_1\le\|e_1\|_1\). Use (7) for \(mRf\). For quadratic products one may replace \(g(\nu)\) by \(g(u)\) at the same cost, because \(\|g\|_\infty\le C_d\delta\) and (4) bounds \(\int|g(\nu)-g(u)|\) by \(C_d\|f\|_{H^1}^2\). In particular \(\int |g(\nu)|^2\le C_d\|f\|_{H^1}^2\), which controls the reciprocal's cubic error. The \(g(u)\) inside quadratic products can then be replaced by \(mRf(u)\), since \(\|g-mRf\|_2\le C_d\delta\|f\|_2\). The mean linear terms cancel by \(\int Rf=\int f\), as do the binomial \(\int f^2\) and \(\int R(f^2)\). This proves (3) for smooth positive-curvature polars.

For arbitrary symmetric convex \(K\) near \(B\), approximate \(h_{K^\circ}\) by smooth rotational averages and add radii tending to zero to give smooth support functions with positive curvature matrix. This preserves symmetry and converges uniformly; gradients converge a.e. (apply the ordinary convergence of gradients of uniformly convergent convex functions at differentiability points to their homogeneous support extensions), and the gradients are uniformly bounded. Reciprocal radial functions therefore converge strongly in \(H^1\) and in \(L^\infty\). The functional in (1) converges by weak convergence of surface area measures and uniform convergence of \(R(\rho^m)\), bounded away from zero. The error estimate in (3) is uniform in the smoothing (for each cutoff \(N\) it is bounded by \(C_{d,N}\delta\) plus a tail constant tending to zero as \(N\to\infty\)). This proves (3) for every such \(K\).

## 2. The signs and affine normalization

The eigenvalue of \(-\Delta_{S^m}\) at degree \(k\) is \(\lambda_k=k(k+m-1)\). By orthogonality and integration by parts, the coefficient of \(\|f_k\|_2^2\) in (3) is
\[
 q_k=\tfrac12\lambda_k+m(\lambda_k-m)r_k+m^2r_k^2 .
 \tag{8}
\]
Only even degrees occur. The scale and linear directions are degrees 0 and 2, for which \(q_k=0\) (in particular \(r_2=-1/m\)). For \(k\ge4\) with \(r_k>0\) we have \(q_k\ge\lambda_k/2\). When \(m\ge3\), for the negative multipliers from degree 6 onward (5) gives \(|m r_k|\le 15/((m+2)(m+4))\le3/7\), so \(q_k\ge\lambda_k/14\). For \(m=2\), \(q_6=21+80(-5/16)+4(25/256)=-231/64\); every later negative multiplier has \(|2r_k|\le 63/128<1/2\). This is the unique negative harmonic degree, of dimension 13. For any nonzero even harmonic \(Y_k\), \(\rho=1+\epsilon Y_k\) defines a symmetric positively curved body for sufficiently small \(|\epsilon|\), because its reciprocal is a positive smooth support function with positive curvature matrix. Taking \(k=6\) and \(k=4\) and applying (3) proves the two sides of the saddle assertion.

When \(d\ge4\), by applying a linear map to a body within \(O(\epsilon_d)\) of the ball we may impose \(|K|=\kappa_d\) and that its covariance \(|K|^{-1}\int_K xx^\top dx\) is scalar, still with \(\delta=O_d(\epsilon_d)\). Indeed the original covariance is within \(O_d(\epsilon_d)\) of \((d+2)^{-1}I\); multiply by its positive inverse square root, normalized to have determinant one, then scale to the indicated volume. The volume equation gives \(\int(1+f)^d=|S^m|\); the covariance equation for trace-free quadratic harmonics \(Y\) gives \(\int Y(1+f)^{d+2}=0\). After subtracting constants and the linear term these imply
\[
 \|P_0 f\|_2+\|P_2 f\|_2\le C_d\delta\|f\|_2.
\]
For \(k\ge4\), (8) bounds \(q_k\ge c_d(1+\lambda_k)\). Insert the last two facts in (3) and reduce \(\epsilon_d\) to obtain, in this normalization,
\[
 \mathcal A(K)-|S^m|\ge c_d\|f\|_{H^1}^2.
 \tag{9}
\]
This proves strictness unless the normalized body is the ball. For all bodies with \(D(K)-1\le\epsilon_d\) the starting near-ball normalization comes from an ellipsoid in the definition of \(D\), so (9) indeed applies in a Banach–Mazur neighborhood.

## 3. Sharp stability exponent

The gradient bound \(\operatorname{Lip}(f)\le C_d\sqrt\delta\) also holds without smoothness, either by the same bound at differentiability points of the polar support or by smoothing. Thus \(|f|\ge\delta/2\) on a geodesic cap of radius \(c_d\sqrt\delta\) surrounding a point of maximum absolute value. For \(m\ge3\), the embedding \(H^1(S^m)\subset L^{2m/(m-2)}(S^m)\) gives
\[
 \|f\|_{H^1}^2\ge c_d\,\delta^2(\delta^{m/2})^{(m-2)/m}
 =c_d\,\delta^{(m+2)/2}.
\]
The direct radial containments give \(D(K)-1\le(1+\delta)/(1-\delta)-1\le C_d\delta\). This proves (2).

For sharpness let \(K_s=B\cap\{|x_d|\le1-s\}\). Its radial perturbation vanishes off two caps of radius \(O(\sqrt{s})\), and on them has size \(O(s)\) and a.e. gradient \(O(\sqrt{s})\) by the formula \(\rho=(1-s)/|u_d|\). Therefore \(\|f\|_{H^1}^2\le C_d s^{(m+2)/2}\) and (3), which does not require normalization, gives the asserted upper bound.

For the lower bound on the Banach–Mazur distance, suppose \(E\subset K_s\subset (1+\eta)E\), and write \(\rho_E(u)^{-2}=u^\top M u\). The radial values of \(K_s\) are exactly 1 in the directions \(e_1\) and \((e_d\pm e_1)/\sqrt2\) for small \(s\). Thus the three quadratic values of \(M\) are in \([1,(1+\eta)^2]\), implying \(e_d^\top M e_d\le2(1+\eta)^2-1\) by adding the last two and subtracting the first. On the other hand \(E\subset K_s\) implies \(e_d^\top M e_d\ge(1-s)^{-2}\). Hence \(\eta\ge c s\); the upper bound \(D(K_s)\le1/(1-s)\) is immediate. This verifies the exponent on actual convex bodies.