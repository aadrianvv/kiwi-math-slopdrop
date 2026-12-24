# Anisotropic free enclosing balls: two different center scales

This extends [the conditional Poisson-cell annulus theorem](calka-schreiber-large-inradius-extremal-shape.md), using its notation with \(k=1\). On the unit sphere in \(\mathbb R^d\), \(d=m+1\ge2\), let the angular halfspace density \(f\) be positive, even, Hölder, with exactly one antipodal pair of minima \(\pm e\). Suppose it is \(C^2\) near those minima and that the tangent Hessian \(H\) of \(F=f/f_*\) at \(e\) is positive definite. Use \(\pm\sqrt{1-|w|^2}e+w\), \(w\in e^\perp\), as charts; evenness makes their Hessians equal. Let \(u=u_r\) be the root of (1) of the annulus theorem, \(s=s_r=\frac r2(u/B_r)^{1/\nu}\), and \(q=q_r=s/(\nu u)\). As there, condition the radial Poisson halfspaces on missing the ball of radius \(r\); a fixed bounded number of extra independent tangent planes is allowed. Denote the radius and center of the smallest enclosing ball by \(R^{\rm free},W\).

**Theorem.** Jointly with the centered outer-radius extreme, one has
\[
 \left(\frac{R^{\rm free}-r-s}{q},\
       \frac{W\cdot e}{q},\ \frac{W-(W\cdot e)e}{q\sqrt u}\right)
   \Longrightarrow (T,V_0,V_T), \tag{1}
\]
where \((T,V)\) is given by
\[
 T=\min_{v=(v_0,v_T)}\ \sup_{(\sigma,y,x)\in\Xi}(x-\sigma v_0-y\cdot v_T),
 \qquad V=\operatorname{argmin}_v,
\]
and \(\Xi\) is Poisson with intensity
\(\frac12(\delta_{-1}+\delta_{+1})(d\sigma)\,\gamma_H(dy)\,e^{-x}dx\).
Here \(\gamma_H=\mathcal N(0,H^{-1})\) on the tangent space. The centered extreme has joint limit \(\sup_\Xi x\) (standard Gumbel), strictly above \(T\) almost surely. The optimizer \(V\) is almost surely unique. The free-radius law is not a location-scale Gumbel law. In particular the center has genuinely different axial and transverse fluctuation scales: the transverse scale is \(\sqrt u\) times larger. The result also applies to the typical cell of a stationary anisotropic Poisson hyperplane mosaic with this even angular density, when centered at its actual incenter and conditioned on its inradius; see [Schneider–Weil, after Theorem 10.4.6](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=499) and the annulus theorem.

### 1. The directional marked process near minima

Write \(X_r(z)=(\rho_r(z)-r-s)/q\) for the radial boundary score. Use disjoint trimmed mesoscopic cubes as in the marked covering argument of the annulus theorem, with coordinate mesh \(\ell=\log(1/a)^{-L}\) for a sufficiently large fixed \(L\) and \(a=\sqrt{2s/r}\). For each trimmed cube, record its maximum score at the cube's representative direction. Height tests below any fixed upper bound use only planes arriving by that upper radius. Thus trims of width a sufficiently large constant times \(a\) make the cubes independent for all these tests. The region omitted in making the trimmed cubes has volume \(O(\ell+a/\ell)\), and a mesh of width \(a/u^2\) there has at most \(C(\ell+a/\ell)(u^2/a)^m\) points.

At fixed mark \(x\), the ball-coverage mean in a cube about \(z\) equals \(F(z)(u+x+o(1))\), since \(B_r(2(s+qx)/r)^\nu=u+x+o(1)\). Accordingly the relative small-box theorem of [the underlying coverage argument, §§1–2](../s0567-boundary-hausdorff-density-laws/sonnleitner-nonuniform-hausdorff-gumbel.md) gives the cube-tail rate times \(1+o(1)\) uniformly over cubes. Its density at \(x=0\) is
\[
 h_r(z)=\frac{F(z)^{m}e^{-u(F(z)-1)}}
               {\int_{S^m} F^{m}e^{-u(F-1)}\,d\sigma};
\]
this is (1) of the annulus theorem with \(k=1\) and the root normalization. The ratio for a mark \(x\) tends to \(e^{-x}\) uniformly in bounded scaled tangent windows about the two minima. In the charts \(z=\sigma\sqrt{1-|w|^2}e+w\), write \(y=\sqrt u\,w\). Laplace's formula gives the weak limit of \(h_r(z)\,d\sigma(z)\) in \((\sigma,y)\) coordinates as the two equal Gaussian masses in the theorem. Uniformly on bounded windows the density ratio is obtained directly by Taylor expansion of \(F\) and the sphere-volume Jacobian. Riemann sums over cubes are valid since \(\ell\sqrt u\to0\) and the relative variation of the local intensities tends uniformly to zero. Differences of tail probabilities give the corresponding mark-interval intensities; the independent rare cube marks therefore converge to \(\Xi\) on fixed compact directional windows and finite mark strips, with location or height sets chosen at continuity boundaries. A bounded number of extra tangent planes has no effect: their caps of angular size \(O(a)\) at the upper mark are covered by \(O(u^{2m})\) net points each at the lower mark, and the uneroded covering mean is at least \(u-O(1)\); the erosion loses \(o(1)\) as in the annulus theorem. The same covering net bound on omitted stripes tends to zero, exactly as there.

For using the marks in an optimization it is essential not to discard far-tangent points solely on the basis of the unpenalized maximum. The following uniform stronger estimate holds: for each \(A,K<\infty\), the probability that a point outside the two scaled tangent balls \(|y|\le R\) satisfies
\[
 X_r(z)>-A-K\bigl(1+\sqrt u\,\operatorname{dist}(z,\{\pm e\})\bigr) \tag{2}
\]
tends to zero as \(R\to\infty\) after \(r\to\infty\). To see this, run the covering test at the location-dependent right side \(x(z)\). In each trimmed cube sandwich the threshold by its extremal values there; it varies by \(O_K(\sqrt u\ell)\). The mean variable satisfies \(\mu(z)=F(z)(u+x(z)+O_{K,A}(1))\) uniformly because \(|x(z)|=O_{K,A}(\sqrt u)\). If \(t(z)=\operatorname{dist}(z,\{\pm e\})\), then \(F-1\ge c t(z)^2\) globally, by the nondegenerate minima and compactness. The ball-cover box rate thus has density bounded above by
\[
 C_{A,K}u^{m/2}\exp(-c u t(z)^2+C_K\sqrt u\,t(z)).
\]
Indeed the ratio to the root density \(h_r\) changes by at most \(C_{A,K}\exp(C_K\sqrt u\,t(z))\); all factors involving positive powers of \(\mu/u\) and the radius are uniformly bounded. The relative small-box theorem is still uniform: the means have order \(u\), the rates times cube volume tend uniformly to zero by the displayed bound, and the strip hypothesis uses \(a/\ell\) times a fixed power of \(u\). Freezing the bounded Hölder density and the threshold changes the mean by \(o(1)\) uniformly. Summing over the far cubes gives a Gaussian-integrable tail in \(R\). For the omitted region, use its net described above and at each net point the smallest radius threshold among nearby centers. The threshold change across this mesh is \(o(1)\) in the mean, including the usual erosion of the caps. The same complete-square estimate \(\mu(z)\ge u-O_{A,K}(1)\) follows from \(F-1\ge c t^2\), so the omitted-net union bound again tends to zero: by (1) of the annulus theorem, \(a^{-m}e^{-u}=O(u^{-m/2})\) for \(k=1\). This proves (2). For \(\Xi\) the analogous estimate follows immediately by integrating its Gaussian density against \(e^{A+K(1+|y|)}\). One may obtain (2) in the model without appended planes, which only decrease the radial scores.

### 2. Two-scale center optimization

For \(v=(v_0,v_T)\) put \(w_r(v)=q(v_0 e+\sqrt u\,v_T)\). For bounded \(v\), the objective \(\max_{z}|\rho_r(z)z-w_r(v)|\) has its normalized value equal to
\[
 \sup_z\{X_r(z)-w_r(v)\cdot z/q\}+o(1)
\]
uniformly. The endpoint of each radial segment wins over the origin for large \(r\) on each fixed bounded set of \(v\); the norm Taylor remainder is \(O_K(q^2u/r)=o(q)\), using \(\rho_r(z)\ge r\) and \(qu/r=s/(\nu r)\to0\). Near either minimum the linear term in the supremum is exactly \(v_0\sigma\sqrt{1-|y|^2/u}+v_T\cdot y\). Elsewhere its magnitude is bounded by \(K(1+\sqrt u\,t(z))\), since the projection onto \(e^\perp\) has norm at most \(t(z)\). By (2), optimization on any compact set of \(v\) can be restricted with arbitrarily high probability to bounded \(y\)-windows and bounded x-strips: the upper extreme is tight by the usual annulus theorem, the exterior cannot exceed \(-A\) uniformly on the compact set, and interior marks below a fixed low cutoff do not contribute if at least one moderately high mark in a bounded window is present. The latter event has probability approaching one as its mark cutoff decreases, by the Poisson limit. Then the marked convergence gives convergence of the objectives uniformly on compact sets in distribution; replacing a direction by its cube representative causes \(o(1)\) error because \(\ell\sqrt u\to0\).

For global optimizer tightness, take small neighborhoods around a finite list of feature vectors \((\sigma,y)\) whose convex hull contains a neighborhood of zero in \(\mathbb R^d\); e.g. take each sign with each vertex of a tangent-space simplex centered at zero. Every such feature neighborhood has positive intensity before integrating \(e^{-x}\,dx\), and hence contains a point with \(x\ge-A\) with arbitrarily high probability as \(A\to\infty\). Any choices in sufficiently small neighborhoods keep a fixed ball in their convex hull. In the finite model use the corresponding actual radial boundary points; the exact features \((\sigma\sqrt{1-|y|^2/u},y)\) preserve the ball for large \(r\). The inequality
\[
 |\rho_r(z)z-w_r(v)|\ge\rho_r(z)-w_r(v)\cdot z
\]
then gives the lower bound \(-A+c|v|\) on the normalized objective for all \(v\), including unbounded \(v\). The centered objective is tight, so all minimizers are tight in the two-scale coordinates. The same coercivity applies in the limiting model. Local finiteness of active candidate planes on compact \(v\)-sets follows from the Gaussian-exponential integral above. An active tuple at a minimum has 0 in the convex hull of its features. Almost surely no tuple of at most \(d\) features has this property: after conditioning on their signs, the matrix with first row those signs and remaining independent Gaussian rows has full column rank. No \(d+2\) affine planes can be active at a common \((v,t)\), since their heights have a joint density independent of the features. Thus \(d+1\) features positively span at the minimizer and every nonzero displacement strictly increases at least one active affine form. This proves unique attainment and (1). At \(v=0\) there is a unique maximum mark with positive gap to the second; the objective is locally a maximum of finitely many planes, so moving a little toward that nonzero feature strictly lowers it.

### 3. Explicit free law and left tail

Write \(\mu=\tfrac12(\delta_{-1}+\delta_{+1})\otimes\gamma_H\) for the feature probability and
\[
 Z(v)=\int e^{-v\cdot a}\,\mu(da)=\cosh(v_0)\exp\bigl(v_T^\top H^{-1}v_T/2\bigr),\quad
 B(v)=\frac1{(d+1)!}\int_{\text{positive spanning}}
    |\det[(1,a_i^\top)]_{i=1}^{d+1}|e^{-v\cdot\sum_i a_i}\prod_i\mu(da_i).
\]
The Poisson tuple change of variables from \(x_i=t+v\cdot a_i\) gives the density \(B(v)e^{-(d+1)t}\exp(-e^{-t}Z(v))\) for \((T,V)\), as in the isotropic proof. The Gaussian linear-exponential integrability makes \(B\) finite and continuous, and \(B(0)>0\) by choosing an open positive-spanning configuration. Thus \(V\) has continuous positive density \(g(v)=d! B(v)Z(v)^{-d-1}\), and \(e^{-T}Z(V)\) is independent Gamma\((d+1,1)\). The unique minimum of \(Z\) is at zero, with Hessian \(\operatorname{diag}(1,H^{-1})\). For \(w=e^{-t}\to\infty\), the gamma upper-tail polynomial and Laplace's formula yield
\[
 \Pr(T\le t)\sim
 \frac{g(0)(2\pi)^{d/2}\sqrt{\det H}}{d!}\, w^{d/2}e^{-w}.
\]
Exterior domination follows since \(Z\) is bounded away from 1 outside every neighborhood of zero, against the probability density of \(V\); locally apply the positive definite quadratic expansion. A location-scale Gumbel law cannot have the additional polynomial factor. The density of \(V\) near zero is positive in all directions, so neither the axial nor the rescaled transverse law collapses. This proof assumes the stated nondegenerate antipodal minimum pair and does not claim the same scales for a higher-dimensional or non-even minimum set.
