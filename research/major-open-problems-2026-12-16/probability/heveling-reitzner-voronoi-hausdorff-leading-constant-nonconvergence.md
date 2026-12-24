# Voronoi reconstruction can have no leading Hausdorff constant

This is a nonconvergence companion to the [Heveling–Reitzner Hausdorff question, 2009, printed p.722](https://projecteuclid.org/journals/annals-of-applied-probability/volume-19/issue-2/PoissonVoronoi-approximation/10.1214/08-AAP561.pdf#page=4). The [Calka–Chenavier Corollary 2](https://arxiv.org/pdf/1304.0170#page=15) and [Lachièze-Rey–Vega Theorem 4 and Remarks 8–9](https://arxiv.org/pdf/1501.04724#page=25) estimates are prior for the scale, not a leading constant. The companion [exact Hausdorff constants note](heveling-reitzner-voronoi-reconstruction-exact-hausdorff.md) gives the outward constant for every convex body and the inward constants for polytopes, \(C^1\) bodies, and all planar bodies. Here **one fixed strictly convex body, with \(C^2\) boundary away from two points, has distinct exact almost-sure liminf and limsup** at that normalization, in every \(d\ge3\). The phenomenon concerns fixed-body geometry, not a sequence of differently shaped populations.

## 1. Statement and the body

For the marked Poisson coupling and closed-cell reconstruction \(K_\lambda\) of the companion, write \(D^\pm_\lambda\) for the two directed errors, and \(w(C)\) for the volume of the cone template (2) there. Fix \(d\ge3,\ m=d-2\), and any two real numbers \(2<q_1<q_2<\infty\). For any sufficiently large \(a>0\) there is a strictly convex \(K\) with the stated regularity such that
\[
\begin{split}
\liminf_{\lambda\to\infty}\frac{\lambda d_H(K_\lambda,K)^d}{\log\lambda}
  &=\frac{m(1-1/q_1)}{d\,w(C)},\\
\limsup_{\lambda\to\infty}\frac{\lambda d_H(K_\lambda,K)^d}{\log\lambda}
  &=\frac{m(1-1/q_2)}{d\,w(C)},\\[-0.4em]
C&=\{(x,Y,z)\in\mathbb R\times\mathbb R^m\times\mathbb R:\ z\ge a|x|\}.
\end{split}
\tag{7}
\]
The two constants differ. The exact analogous binomial assertion holds in any bounded window \(W\) containing a fixed neighborhood of \(K\), multiplying the right sides by \(|W|\) and using \(n/\log n\). In fact every \(q\in[q_1,q_2]\) gives its corresponding intermediate subsequential constant; the higher-dimensional nonsmooth case cannot simply be assigned a universal convergent shape-dependent coefficient.

Choose a smooth \(q(s)\in[q_1,q_2]\), constant \(q_1\) for \(s\le0\), with \(|q'(s)|\le1\) and alternating arbitrarily long plateaus at \(q_1,q_2\). Let \(B(s)=\int_0^s q(u)\,du\); for \(r>0\) set \(\phi(r)=e^{-B(-\log r)}\) and \(\phi(0)=0\). Then
\[
\phi'(r)=q(-\log r)\frac{\phi(r)}r,\qquad
\phi''(r)=\big(q^2-q-q'\big)(-\log r)\frac{\phi(r)}{r^2}.
\]
Thus \(\phi\) is strictly increasing, convex, \(C^2\) at zero with its first two derivatives zero, and smooth away from zero. For \(r<1\), \(r^{q_2}\le\phi(r)\le r^{q_1}\). Put \(\psi(Y)=\phi(|Y|)\), convex and \(C^2\), including at zero since \(\phi'/r,\phi''\to0\). Take
\[
K=\{F\le0\},\qquad
F(x,Y,z)=a\sqrt{x^2+\psi(Y)^2}+x^2+|Y|^2+z^2-z.
\tag{8}
\]
The first term is convex by convexity of the norm in \((x,\psi)\) and monotonicity in its nonnegative second argument. The quadratic makes \(F\) strongly convex. The sublevel set is bounded, lies inside \(|(x,Y,z)|^2\le z\), and contains \((0,0,\tfrac12)\) in its interior. Wherever \(F\) is differentiable on the level, its gradient is bounded away from zero: the convex tangent inequality at the interior point, of value \(-1/4\), gives this by bounded diameter. Consequently the boundary is \(C^2\) away from the two tips \((0,0,0)\), \((0,0,1)\); the limit tangent cones there are \(C\) and its reflected copy, by the first-order expansion \(F(w)=a|w_x|-w_z+o(|w|)\) at the lower tip and reflection at the upper one. Thus both tips are genuinely nonsmooth.

## 2. Interior upper bounds: regular and tip tests

Use the necessary inside-void test (5) of the companion. For \(t>0\) small consider a net with separation \(\varepsilon t\) in the shallow strip \(\operatorname{dist}(y,K^c)\le At\), where \(A\) will be chosen large but fixed. For each net center \(y\) choose a nearest \(p\in\partial K\); thus \(|y-p|\le At\). A Hausdorff inward exceedance \(>t\) at a shallow point implies exceedance \(>t'=(1-\varepsilon)t\) at some such net center. Deep points have the earlier simpler empty-ball estimate \(O(t^{-d})e^{-\lambda\kappa_d(A-\varepsilon)^d t^d}\), so take \(A\) large enough for each positive threshold being tested. Write \(R_0(p)=\sqrt{x_p^2+\psi(Y_p)^2}\). Split the shallow centers into regular \(R_0(p)>Lt\) and tip \(R_0(p)\le Lt\), with \(L\) large but fixed.

*Regular sites.* The net size is \(O(t^{-(d-1)})\), by the convex shell-volume bound. On \(B(p,(A+5)t)\), \(R_0\ge Lt/2\) for \(L\) large, since it is uniformly Lipschitz on the fixed bounded neighborhood. The Hessian of \(\sqrt{x^2+\psi(Y)^2}\) has norm at most \(\|D(x,\psi)\|^2/R_0+\|D^2\psi\|\) by differentiating the Euclidean norm; both numerator derivative norms are uniformly bounded. Taylor’s formula gives \(F(p+w)=\nabla F(p)\cdot w+O_{K,A}(t/L+t^2)\) uniformly on this ball. By the uniform gradient lower bound, for any given \(\delta>0\), choosing \(L\) large means that \(K\) contains the inward tangent halfspace shifted inward by \(\delta t\), within \(B(p,(A+5)t)\). Since \(y\) is in the unshifted supporting halfspace, \(B(y+v,(D_H(v)-\delta t)_+)\subset K\) for \(|v|\le t'\), with \(H\) the translated-to-zero tangent halfspace; all points in these balls are within \((A+2)t\) of \(p\). This supplies an open template in \(W_K(y,t')\) of volume at least \(t'^d(w(H)-o_\delta(1))\), since as the radius decrease vanishes the open balls grow to the full open template. Thus the usual regular exponent is \((d-1)/(d\,w(H))=:b_d^-\).

*Tip sites.* For \(R_0(p)\le Lt\), necessarily \(|x_p|\le Lt,\ |Y_p|\le \phi^{-1}(Lt)\), and \(p\) approaches one of the two tips uniformly. For small \(|Y|\) define the two axis-profile points \(p_\pm(Y)=(0,Y,z_\pm(Y))\) by the two roots of \(z-z^2=|Y|^2+a\psi(Y)\). They are uniformly Lipschitz graphs near zero, since the root derivatives' denominators \(1-2z\) stay away from zero. The corresponding \(z_p\) differs from its profile root by \(O_{K,L}(t)\): the right side increases by \(x_p^2+a(R_0(p)-\psi(Y_p))=O_{K,L}(t)\). Thus all tip centers lie in the \(O_{K,A,L}(t)\)-tube of those two \(m\)-graphs over \(|Y|\le\phi^{-1}(Lt)\). Cover the parameter ball by \(O((1+\phi^{-1}(Lt)/t)^m)\) balls of radius \(t\), and use uniform Lipschitzness and the net's separation inside their enlarged images. This bounds the number of tip centers by
\[
O\big((1+\phi^{-1}(Lt)/t)^m\big).
\tag{9}
\]
Their flower volume has the uniform lower bound \(t'^d w(C_\delta)\) for every fixed small \(0<\delta<1\) and all small \(t\), where \(C_\delta=\{w_z\ge a|w_x|+\delta|w|\}\); reflect the last coordinate at the upper tip. In fact for \(|w|\le3t\), the change of the square-root term is at most \(|w_x|+o(1)|w_Y|\) by the norm's triangle inequality and \(\nabla\psi\to0\) near zero. The quadratic-minus-linear term changes by \(-w_z+o(1)|w|\) at centers tending to the lower tip (and \(+w_z+o(1)|w|\) at the upper tip). Thus \(F(y+w)\le F(y)\le0\) for \(w\in C_\delta\cap3tB\). Any cone-depth ball for \(|w|\le t'\) lies within \(2tB\), so contributes to (5). As \(\delta\downarrow0\), the cone volumes \(w(C_\delta)\uparrow w(C)\): every ball with center in \(C\) and radius strictly below the positive cone depth lies compactly inside \(C\), therefore lies in some \(C_\delta\). This exhausts the open template, of volume \(w(C)\).

## 3. Tip lower bounds

Let \(|Y|\le\phi^{-1}(\delta t)\) for fixed small \(\delta>0\), and center at \(p=p_-(Y)\). For \(|w|\le4t\),
\[
F(p+w)-F(p)\ \ge\ a|w_x|-a\psi(Y)-w_z-o(1)t,
\]
uniformly on these centers, by dropping the nonnegative square norm \(|w|^2\) and using \(p\to0\). Thus \(K\cap B(p,4t)\) lies in \(p+t(C-\delta'e_z)\) for \(\delta'=(a+1)\delta\) once \(t\) is small. For a test location \(x\in\overline B(p,t)\), its depth in \(K\) is no larger than its depth in that translated cone: a cone-complement point within the infimum distance, plus arbitrarily small error, lies within \(B(p,4t)\) since that distance is at most \((1+\delta')t\). If the location is outside the translated cone its depth in \(K\) is already zero. Therefore the swollen template (6) has measure at most \(t^d w_{\gamma,\delta'}\), where \(w_{\gamma,\delta'}\) is the measure of the swollen unit template for \(C-\delta'e_z\) centered at zero with swelling \(\gamma\). When \(\gamma,\delta'\downarrow0\) these bounded compact sets decrease to \(\mathcal W(C)\), as seen by taking convergent center witnesses. So \(w_{\gamma,\delta'}\downarrow w(C)\). By the outside occupancy construction in the companion, an inward exceedance at \(p\) is forced by an inside void of this measure and finitely many exterior occupancies of probability \(1-o(1)\), independent of the void. This witness has probability at least \((1-o(1))e^{-\lambda t^d w_{\gamma,\delta'}}\).

A fixed large-multiple-of-\(t\) separated grid in the parameter ball \(|Y|\le\phi^{-1}(\delta t)\) gives at least \(c_{\delta,K}(\phi^{-1}(\delta t)/t)^m\) independent tests: parameter separation implies spatial separation, and witnesses are contained in \(B(p,4t)\). These counts diverge since \(\phi(r)\le r^{q_1}\) near zero.

## 4. The resulting two constants

Choose each successive constant plateau in \(q(s)\) with length much larger than all the previous lengths combined (fixed smooth transition widths suffice for the derivative bound). At the halfway point \(s_j\) of the \(j\)-th plateau, \(B(s_j)/s_j\to q_i\) along the parity with plateau value \(q_i\). Take \(t_j=e^{-B(s_j)}\), and choose \(\lambda_j>e\) from \(t_j^d=\log\lambda_j/\lambda_j\). For every fixed \(b>0\),
\[
\frac{\log\phi^{-1}(b t_j)}{\log t_j}\to\frac1{q_i},\qquad
\frac{\log(\phi^{-1}(b t_j)/t_j)}{\log\lambda_j}
   \to \frac{1-1/q_i}{d}.
\tag{10}
\]
Indeed \(B'\) is bounded above and away from zero, so multiplication of \(t_j\) by \(b\) changes the inverse \(s_j\) by only \(O_b(1)\). Also \(-\log t_j/\log\lambda_j\to1/d\). The \(\lambda_j\)'s grow at least geometrically. Every intermediate value can be treated similarly using continuity of \(B(s)/s\) between the plateaus. Almost surely this holds simultaneously: apply it first to a countable dense set of values, then use closedness of the cluster set of the bounded normalized errors.

Along such a sequence, test \(t=c^{1/d} t_j\). The regular union bound from §2 decays polynomially above \(b_d^-\). The tip union bound has count exponent \(m(1-1/q_i)/d\) by (9)–(10), and void exponent as close as desired to \(c w(C)\) by small \(\delta,\varepsilon\), giving polynomial decay whenever \(c>m(1-1/q_i)/(d w(C))\). Conversely the independent tests of §3 have the same count exponent and void exponent as close to \(c w(C)\) as desired. Below that threshold the expected number of witness successes is at least a positive power of \(\lambda_j\), giving summably small no-success probability. The universal inward lower bound \(b_d^-\) of the companion supplies the other component. Hence Borel–Cantelli gives exact subsequential inward constant
\[
\max\{b_d^-,\,m(1-1/q_i)/(d\,w(C))\}.
\]
Globally the same bounds restrict the inward liminf and limsup to the corresponding \(q_1\) and \(q_2\) endpoints: from the two power bounds for \(\phi\), \(\phi^{-1}(b t)\) lies between \((b t)^{1/q_1}\) and \((b t)^{1/q_2}\) for small \(t\). Apply the same polynomial upper failures and independent lower test counts on an arbitrarily fine geometric intensity mesh, enforcing necessary voids at the lower time for upper bounds, and test voids through the upper time and test occupancies by the lower time for lower bounds, exactly as in §5 of the companion. A strict exponent gap absorbs the mesh ratio and arbitrarily small template enlargements. This proves the matching global inequalities as well as (10) subsequences.

Finally \(w(C)\le2^d\kappa_d\alpha/(2\pi)\), where the wedge opening \(\alpha=2\arctan(1/a)\) tends to zero as \(a\to\infty\). Choose \(a\) so large that even \(m(1-1/q_1)/(d w(C))\) exceeds the outward constant \((d-1)/(d\kappa_d)>b_d^-\) from the companion. Both measured subsequential limits and their global envelopes are then for the full Hausdorff distance, proving (7). The bounded-window Poisson proof is unchanged, as the test sets stay close to \(K\). For the binomial assertion, the \(n\)-th marked arrival is asymptotic to \(n/|W|\). Each endpoint subsequence can also be taken at arrival times: the above strict exponent comparison holds uniformly on sufficiently short multiplicative time intervals about each testing intensity (use the same lower/upper end void/occupancy transfer), and such intervals eventually contain window arrivals almost surely. This preserves the two distinct limits on the discrete arrival sequence and the matching global bounds.
