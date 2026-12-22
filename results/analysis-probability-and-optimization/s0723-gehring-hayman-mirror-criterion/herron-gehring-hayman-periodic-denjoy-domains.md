# Unrestricted Gehring–Hayman comparison for periodic slit and porous Denjoy domains

Companion to the mirror-pair criterion for Herron's [Pondicherry 2006 Problem 2(b), p. 273](https://www.math.utu.fi/projects/pondicherry/pondy06_openprob.pdf#page=1). Let \(E\subsetneq\mathbb R\) be nonempty, closed and periodic, and put \(\Omega=\mathbb C\setminus E\). Write \(A=\mathbb R\setminus E\). Similarity allows period \(1\), without changing the best comparison constant.

**Theorem.** The Euclidean lengths of all globally shortest Poincaré geodesics in \(\Omega\) are bounded by a constant times the lengths of arbitrary same-endpoint competitors in either of these two regimes:
* \(E/\mathbb Z\) is a finite union of closed arcs and points on the circle. In particular this allows arbitrarily many asymmetric slits of different positive lengths and isolated punctures in one period.
* \(E\) is uniformly locally porous on the line: there exist \(c,r_0>0\) such that for each \(x\in E\) and \(0<r\le r_0\), the interval \((x-r,x+r)\) contains an open interval of length \(cr\) disjoint from \(E\). This includes periodic repetitions of the ordinary middle-thirds Cantor set.

The constant may depend on \(E\). At large heights the mirror-pair check is automatic for **every** periodic \(E\). There are periodic \(E\) for which the comparison fails, even with uniformly perfect boundary: repeat the sparse-gate example below. Thus periodicity alone does not decide the Euclidean property. On the other hand, all these periodic Denjoy domains are non-Gromov-hyperbolic for both the hyperbolic and quasihyperbolic metrics by [Hästö–Lindén–Portilla–Rodríguez–Tourís, Corollary 1.3](https://arxiv.org/pdf/0806.0097#page=3). That prior concerns a different property. Exact periodic Euclidean comparison was not found in our targeted searches; an earlier structural reference is [Rodríguez–Sigarreta 2012](https://doi.org/10.1017/S0013091509000686), which compares one-sided arcs for the hyperbolic metric.

## 1. Universal periodic large-height reduction

We use two facts from the reflection-double criterion. First, it suffices to bound the Euclidean length for **every** minimizing mirror path \(z\to\bar z\) by \(C\,\operatorname{dist}(z,A)\). The shortest inner Euclidean length of such a pair is \(2\operatorname{dist}(z,A)\). Its hyperbolic minimizers are perpendiculars to the nearest developed real gate, followed by reflection, and have upper half from \(z\) to a point \(t\in A\) minimizing hyperbolic distance to \(A\). Second, an ambient minimizing geodesic in the closed upper side has Euclidean length at most \(C_0\) times its endpoint chord, universally. Thus it suffices to bound \(|z-t|\) by \(C\,\operatorname{dist}(z,A)\) for every closest-gate foot.

Choose \(w_0\in\exp(2\pi i E)\subset\{|w|=1\}\). The exponential is a covering of \(\Omega\) onto \(\mathbb C^*\setminus\exp(2\pi i E)\), so Poincaré densities pull back exactly. The latter domain is contained in \(\mathbb C\setminus\{0,w_0\}\). By the Beardon–Pommerenke–Minda point-pair bound as stated in [Rodríguez–Sigarreta, Theorem 2.9, p. 249](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/DB8336F9C2EDE53EF8C70DC2DBE8B620/S0013091509000686a.pdf/location_of_geodesics_and_isoperimetric_inequalities_in_denjoy_domains.pdf#page=5),
\[
\lambda_\Omega(x+iy)\ge \frac{2\pi}{k_0+2\pi y}=\frac1{y+B}
\quad (y\ge0,\ x+iy\in\Omega),\qquad B=k_0/(2\pi).
\tag{1}
\]
Here \(\lambda_{\mathbb H}(z)=1/\Im z\); the unit separation of \(0,w_0\) and the factor \(2\pi|w|\) from the covering are essential. In the upper open halfplane also \(\lambda_\Omega\le1/y\) by monotonicity.

Fix a real gate point \(s_0\). For \(z=x+iy\) use a translate \(s_0+k\) at horizontal distance at most \(1/2\). Travel vertically to height \(1\), horizontally at height \(1\), then vertically to \(s_0+k\). The final upper segment has uniformly bounded hyperbolic length (it is a translate of one compact segment in \(\Omega\)); the two other legs cost at most \(|\log y|+1/2\). For the minimizing upper half to \(t\), (1) and the half-plane distance formula consequently give
\[
\operatorname{arcosh}\!\left(1+\frac{(x-t)^2+y^2}{2B(y+B)}\right)
 \le h_\Omega(z,t)\le |\log y|+C_E .
\tag{2}
\]
For \(y\ge1\) this gives \(|x-t|\le C_E' y\), and \(\operatorname{dist}(z,A)\ge y\). For \(y\) bounded below by any positive \(\eta\), the remaining \(\eta\le y\le1\) is automatic too. Thus only \(y\downarrow0\) in one period needs analysis. Note also from (1) that any upper arc of bounded hyperbolic length starting at bounded \(y\) has bounded Euclidean length: multiplying \(d\ell_h\ge |dy|/(y+B)\) bounds its maximum height, after which (1) also controls horizontal and Euclidean movement. All statements concern the upper reflected half, so no assumption about geodesic winding in the exponential quotient is made.

## 2. Finite pattern: four local models

Periodicity and compactness reduce us to \(z\to a\) with \(a\) on the real line in a bounded period interval. The finite-pattern assumption leaves the following exhaustive local cases.

**Gate interior.** Near \(a\in A\) the short straight vertical comparison gives \(k_\Omega(z,\bar z)\lesssim y\), with \(\delta_\Omega(z)\) bounded above and below. By [Buckley–Herron Theorem A](https://arxiv.org/pdf/1704.07193#page=2), every hyperbolic minimizer has \(k\)-length \(O(y)\). Together with \(|\log\delta(p)-\log\delta(q)|\le k(p,q)\), this bounds its Euclidean length by \(O(y)\). The distance to \(A\) is \(y\) in this case.

**Isolated puncture.** For \(z\) near an isolated \(a\in E\), let \(\rho=|z-a|\). The shorter circular arc of radius \(\rho\) centered at \(a\) from \(z\) to \(\bar z\) has length at most \(\pi y\), entirely at boundary distance \(\rho\), since other components of \(E\) stay a fixed distance from \(a\). Thus the minimizing mirror path has \(k\)-length \(O(y/\rho)\le O(1)\). Its boundary distance is everywhere \(O(\rho)\) by the log-distance inequality. Its Euclidean length is \(O(y)\), and the infimal distance to \(A\) is again \(y\), even when \(\Re z=a\).

**True slit endpoint.** Suppose \(a\) is adjacent on one side to an open real gate \(I\) and on the other to an interval in \(E\). The developed upper side \(C\) in the disk has Jordan closure: the Klein homeomorphism of the closed disk makes it Euclidean convex with nonempty interior. Carathéodory therefore makes the developing map from the upper halfplane to \(C\) a homeomorphism of prime-end boundaries, which here are the actual Jordan boundary in the cover and the compactified real line in the source. The gate \(I\) maps to its complete geodesic wall. The nearby deleted real interval maps to an arc of the ideal circle, because the only finite boundary points of \(C\) in the covering plane are the real walls. Thus the ideal endpoint corresponding to \(a\) is not an accumulation point of any other walls' ideal endpoints: their physical endpoints stay outside an open relative neighborhood of \(a\) in the compactified axis, and boundary correspondence is a homeomorphism.

Use a real Möbius normalization in the upper-half-plane cover taking that ideal endpoint to \(0\) and the other ideal endpoint of \(I\)'s wall to infinity. Denote by \(W=\phi(z)\) the resulting developing point; the selected wall is the imaginary axis. All other wall endpoints have modulus at least some \(\eta>0\), apart from a possible endpoint at infinity. For a wall with endpoints \(\alpha<\beta\) finite, its distance satisfies
\[
\sinh d(W,\ell)=\frac{|(u-\alpha)(u-\beta)+v^2|}{(\beta-\alpha)v},
\qquad W=u+iv .
\]
When \(|W|\ll\eta\), the numerator is at least \(|\alpha\beta|/2\) and \(|\alpha\beta|/(\beta-\alpha)\ge\eta/2\), including when the endpoint signs differ. A vertical wall has the same lower bound up to a constant from \(|u-\alpha|/v\). In contrast the imaginary-axis wall has value \(|u|/v\). It follows that the wall of \(I\) uniquely wins throughout a sufficiently small neighborhood. The other walls even miss a fixed half-disk around \(0\), by the same estimates, so \(C\) there is exactly one quadrant.

The square \(\psi(z)=\phi(z)^2\) sends that quadrant to a halfplane. It is real on the two nearby source real intervals and extends by Schwarz reflection to a neighborhood of \(a\). It is locally univalent there: the two reflected open halves have images in opposite open halfplanes, the map is univalent on either half, and the two real branches at \(a\) have opposite signs and are each injective by boundary correspondence. Hence \(\psi'(a)\ne0\), and \(\psi\) is bi-Lipschitz on a sufficiently small ordinary disk. The inverse physical foot \(t\in I\) has \(\phi(t)=i|\phi(z)|\), so \(\psi(t)=-|\psi(z)|\). For \(s\) on the nearby portion of \(I\), \(\psi(s)\le0\), giving
\[
|\psi(t)-\psi(s)|\le|\psi(z)-\psi(s)|.
\]
Choosing arbitrarily good Euclidean nearest competitors \(s\) (necessarily on this nearby portion when \(z\) is sufficiently close to \(a\)) and using local bi-Lipschitz bounds yields \(|z-t|\lesssim\operatorname{dist}(z,A)\). This handles even tangential approaches from the two sides, without a relative lower bound on \(y/|z-a|\).

**Slit interior.** Let \(a\) lie in the interior of a nondegenerate real segment \(J\subset E\), and restrict to a neighborhood of \(a\) away from \(J\)'s endpoints. By monotonicity, the exterior of \(J\) gives
\[
\lambda_\Omega(u+iv)\ge 1/v-O(1),\qquad v>0,
\tag{3}
\]
uniformly in a small upper neighborhood. To see the leading coefficient explicitly, affinely normalize \(J=[-1,1]\). The map \(\zeta\mapsto\zeta-\sqrt{\zeta^2-1}\) (branch asymptotic to \(\zeta\) at infinity) takes its exterior in the plane conformally onto a punctured disk. On the interior of the upper segment it extends analytically across the real line to the unit circle and has nonzero derivative. The identity \(\lambda_{\mathbb D^*}(w)=(|w|\log(1/|w|))^{-1}\), together with \(1-|f(u+iv)|=|f'(u)|v+O(v^2)\), proves (3).

Take a small fixed \(R>0\) so the upper half of \(B(x,R)\) lies in the region of (3), and the real interval \((x-R,x+R)\) has no gate, for \(z=x+iy\) near \(a\). The upper minimizing leg to \(t\) must first exit this ball at \(q\) in the open upper side. Its prefix from \(z\) to \(q\) has Euclidean length \(O(R)\) by the one-sided comparison, and
\[
\cosh d_{\mathbb H}(z,q)
=1+\frac{|z-q|^2}{2y\Im q}\ge1+\frac{R}{8y}
\quad (y<R/2).
\]
Thus (3) gives prefix hyperbolic length at least \(\log(1/y)-O(1)\). But (2) gives total length at most \(\log(1/y)+O(1)\). The remaining length from \(q\) to \(t\) is hyperbolically bounded, so its Euclidean length is bounded by (1); hence \(|z-t|\lesssim1\). Since \(\operatorname{dist}(z,A)\ge R\), this is precisely what is needed. The subtraction here is why only a coarse multiplicative lower density near the slit interior would not suffice.

Each local constant may depend on the chosen neighborhood. A finite subcover of the real period and the away-from-zero estimate of §1 give a single mirror constant. This proves the finite-pattern assertion.

## 3. Locally porous patterns and a periodic negative

For the porous case only \(0<y\ll r_0\) remains. If \(d=\operatorname{dist}(x,E)>y\), the straight vertical path has \(k\)-length at most \(2y/d\), and \(\delta_\Omega(z)=\sqrt{y^2+d^2}\le\sqrt2d\). The same argument as for an isolated puncture gives Euclidean minimizing length \(O(y)\). If \(d\le y\), take a closest point of \(E\) and apply porosity at radius \(y\). There is a gate midpoint \(s\) with \(|s-x|\le2y\) and \(\delta_\Omega(s)\ge cy/2\). From \(z\) go horizontally at height \(y\) to \(s+iy\), then vertically to \(s\) and reflect. The horizontal boundary distances are at least \(y\), and on the vertical leg they are at least \(cy/2\). The resulting path has bounded \(k\)-length. The true mirror geodesic has uniformly bounded \(k\)-length as well, starts at boundary distance at most \(\sqrt2 y\), and has Euclidean length \(O_c(y)\). Since a porous \(E\) has empty interior, \(\operatorname{dist}(z,A)=y\). This proves the porous assertion.

For failure, in one period keep the tiny gates \(I_n=(2^{-n-2}-e^{-n^3-20},2^{-n-2}+e^{-n^3-20})\) and the fixed gate \(J=(1/2,3/5)\), and repeat all by integer translation. For endpoints \(2^{-n-2}\pm i2^{-2n-4}\), the same vertical comparison and \(k\)-length argument as in the reflection-double manuscript applies verbatim: through its own gate a minimizing path would pay \(\Omega(n^3)\) in \(k\), while the competitor via \(J\) costs \(O(n)\). Every other gate is horizontally at distance \(\Omega(2^{-n})\); the straight competitor has length \(O(2^{-2n})\). Thus Euclidean stretch diverges. Pairwise real gap separation is at least the larger of the two lengths even across periods, so a real boundary point whose annulus between \(r/4\) and \(r\) met no boundary would lie between two distinct gaps each of length at least \(3r/4\) with separation at most \(r/2\), impossible. The boundary is uniformly perfect.