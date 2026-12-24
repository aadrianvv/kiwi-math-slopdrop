# Arbitrarily slow inverse stability for determining parallel X-rays

**Scope.** Gardner's *Geometric Tomography* (1995; second ed. 2006), Problem 1.5, asks for quantitative stability of planar parallel X-rays. The author's [September 2026 update, p. 6](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6) explicitly distinguishes the open noisy problem from the exact-data bound of [Dulio–Longinetti–Peri–Venturi, Theorem 1.1](https://doi.org/10.1016/j.aam.2007.06.001). [Volčič (1984), pp. 199–200](https://page-one.springer.com/pdf/preview/10.1007/BFb0072615) proves qualitative continuous invertibility in the Hausdorff Steiner-symmetral topology for each determining set. Neither statement gives a noisy inverse modulus uniform over good choices of directions. Here even a **fixed** determining set can have inverse slower than any prescribed modulus, and all Hölder powers fail for a residual set of determining choices. This is a pairwise local obstruction, not a classification of the modulus of every fixed direction set or a claim that the full Problem 1.5 is solved. In particular it is not an instability result with one argument fixed equal to the disk.

Write \(X_\theta K(t)=\mathcal H^1(K\cap\{x:\langle x,e_\theta\rangle=t\})\), so \(\theta\) describes the projection axis, perpendicular to the actual rays. For a finite ordered tuple \(\Theta=(\theta_1,\ldots,\theta_k)\), let \(E_\Theta(K,L)=\max_j\|X_{\theta_j}K-X_{\theta_j}L\|_\infty\). One may replace this by any finite \(L^p\) data norm (\(1\le p<\infty\)), or by the maximum Hausdorff distance of the corresponding Steiner symmetrals with their centers on the common axes.

**Theorem.** Fix \(k\ge4\) and a nondecreasing function \(\omega:[0,\infty)\to[0,\infty)\) with \(\omega(t)\to0\) as \(t\downarrow0\). There is a residual subset of ordered tuples of distinct unoriented axes in \((\mathbb R/\pi\mathbb Z)^k\) for which the X-rays determine *every* planar convex body, but neither area of the symmetric difference nor Hausdorff distance is bounded by \(C_\Theta\omega(E_\Theta)\), for any finite \(C_\Theta\), in any neighborhood of the unit disk. The counterexamples are equal-area, origin-symmetric, positively curved real-analytic bodies; their radial functions converge to that of the disk uniformly on every compact complex strip. The directions are held fixed along the whole sequence. There is also one residual set of determining tuples for which **all** estimates \(C_{\Theta,\beta}E_\Theta^\beta\), \(\beta>0\), fail simultaneously. Body comparison is in the recorded coordinates, not modulo rotation.

## 1. Smooth exact ambiguities on angular grids

For any even \(m\ge4\), set \(a_m=e^{-m^2}/100\) and \(s_m=(1+a_m^2/2)^{-1/2}\). Let \(K_m^\pm\) have polar radial function
\[
  \rho_m^\pm(\phi)=s_m(1\pm a_m\sin(m\phi)).
\]
They are analytic and origin-symmetric. To see uniform positive curvature and convexity directly, their squared gauges are \(F_m^\pm(r e_\phi)=r^2 H_m^\pm(\phi)\), where \(H_m^\pm=(\rho_m^\pm)^{-2}\). In the orthonormal polar frame the Hessian is
\[
  \nabla^2 F_m^\pm=
  \begin{pmatrix}2H_m^\pm&(H_m^\pm)'\\ (H_m^\pm)'&2H_m^\pm+(H_m^\pm)''\end{pmatrix}.
\]
It lies between \(I\) and \(3I\) for all sufficiently large \(m\), since the deviation is \(O(a_m m^2)\). The gauges are \(C^1\) at zero, so integrating on each side of zero when necessary shows global \(1\)-strong convexity. Their unit level sets are regular since the radial derivative is nonzero. Uniform strip convergence follows from \(a_m e^{m|\operatorname{Im}\phi|}\to0\).

Area of both bodies is \(\pi\). Polar integration gives the exact difference
\[
 |K_m^+\triangle K_m^-|=\tfrac12\int_0^{2\pi}
     |(\rho_m^+)^2-(\rho_m^-)^2|\,d\phi=8s_m^2 a_m.
\]
At a maximum of \(\sin(m\phi)\), both radial derivatives vanish and the radial unit vector is the outward normal of each body. In that direction their support numbers differ by \(2s_ma_m\). The radial comparison also gives \(d_H\le2s_ma_m\), so \(d_H=2s_ma_m\).

Reflection \(Q_\theta\) across the \(\theta\)-axis preserves the value of \(X_\theta\). If \(\theta_0\in\pi\mathbb Z/m\), then \(\sin(m(2\theta_0-\phi))=-\sin(m\phi)\); thus \(Q_{\theta_0}K_m^+=K_m^-\). For \(\theta=\theta_0+\delta\), the same reflection identity reads \(Q_\theta K_m^+=R_{2\delta}K_m^-\), with \(R_\psi\) the rotation through \(\psi\). Consequently the actual data error at \(\theta\) equals the error between the single body \(K_m^-\) and its rotation \(R_{2\delta}K_m^-\).

## 2. Uniform noisy estimate, including tangent lines

Put \(F=F_m^-\) and \(G=F\circ R_{-2\delta}\). On \(|x|\le2\), the mean value estimate for \(H_m^-\) gives \(|F-G|\le b=C a_m m|\delta|\). Assume \(b<1/2\), as is automatic for our angles and large \(m\). All level sets \(F\le1+b\) and \(G\le1\) are inside \(|x|<2\), since \(\rho_m^-\to1\). For any affine line \(\ell\), both their level-one chords lie in \(J=\ell\cap\{F\le1+b\}\) and both contain \(\ell\cap\{F\le1-b\}\). If \(x\in J\) is at least \(2\sqrt b\) from both endpoints, \(x\pm2\sqrt b\,v\) lie in \(J\), where \(v\) is a unit vector along \(\ell\). Strong convexity gives \(F(x)\le(1+b)-(2\sqrt b)^2/2=1-b\). Thus the part of \(J\) where the two chord indicators can differ has length at most \(4\sqrt b\), also when \(J\) is shorter than that or empty. This proves
\[
  \|X_\theta K_m^+-X_\theta K_m^-\|_\infty
       \le C\sqrt{a_m m\,\operatorname{dist}(\theta,\pi\mathbb Z/m)}.
\tag{1}
\]
The support of all profiles lies in \([-2,2]\), so finite \(L^p\) bounds follow, including the sum over the fixed \(k\) axes.

The direct radial ratio likewise yields \((1-Cb)K_m^-\subset R_{2\delta}K_m^-\subset(1+Cb)K_m^-\). Steiner symmetrization is monotone and commutes with positive dilations about the origin. Its result has radius at most \(2\) for these bodies by monotonicity against the radius-2 ball, and it is identical for a body and its reflection across the projection axis. The Hausdorff difference between the two relevant Steiner symmetrals is therefore at most \(Cb\). This verifies the Volčič data topology as well.

## 3. Fixed determining directions, arbitrary rates

Take any positive numbers \(\eta_m\le1\) for even \(m\ge4\). For every \(M\), the union over even \(m\ge M\) of
\[
 \big\{\Theta:\ \max_j\operatorname{dist}(\theta_j,\pi\mathbb Z/m)<\eta_m\big\}
\]
is open and dense in the open space of distinct tuples. Density follows from the actual grid points: even meshes tend to zero in every fixed open box. The intersection over \(M\) is residual, so each tuple in it has infinitely many such \(m\).

Intersect this residual subset with the residual set where the cross ratio of the first four directions is transcendental. Indeed on a local projective coordinate chart the cross ratio is a nonconstant fractional linear function of the fourth coordinate for any fixed first three distinct ones. Each prescribed algebraic value has closed nowhere-dense level on the distinct-tuples space, and the algebraic values are countable. [Gardner–McMullen (1980), Theorems 1 and 4](https://doi.org/10.1112/jlms/s2-21.1.171), also identified in the [1984 primary preview, p. 200](https://page-one.springer.com/pdf/preview/10.1007/BFb0072615#page=2), imply that these four X-rays already determine every planar convex body: the forbidden configurations are linearly equivalent to subsets of regular-polygon directions, whose cross ratios are algebraic. A common \(90^\circ\) rotation from projection axes to ray directions does not change this criterion.

Choose \(\eta_m\) so small that \(\omega(C_k\sqrt{a_m m\eta_m})\le a_m^2\), with \(C_k\) covering the three indicated data conventions. For each fixed tuple in the resulting residual subset, (1) on an infinite subsequence and the two exact body-distance formulas prove the asserted failure for every fixed \(C_\Theta\). The data errors are not zero, by determination. For simultaneous failure of all powers take instead \(\eta_m=e^{-m^3}\). This conclusion is **Baire-generic, not a full-Lebesgue-measure statement**. It does not contradict continuity of the inverse on bounded normalized classes: each individual determining tuple has a modulus, but no preassigned modulus works on this residual collection without depending on the tuple.

The smooth profiles use the same reflection principle as the regular-polygon exact examples underlying the zero-noise literature. The difference is the simultaneous approximation of one fixed determining set at infinitely many angular grids, with no lower bound on the approximation errors and with analytic input class held uniform. A focused search for this fixed-set no-Hölder/arbitrarily slow conclusion (including Volčič's named problem and Diophantine formulations) did not find an exact predecessor. The author update and published exact estimates do not settle it; the accessible Volčič primary preview states only qualitative inverse continuity, and no claim is made about inaccessible later pages.
