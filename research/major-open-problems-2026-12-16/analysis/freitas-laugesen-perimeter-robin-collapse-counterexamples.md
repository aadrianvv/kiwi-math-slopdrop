# The disk does not minimize the perimeter-scaled first Robin eigenvalue

For a bounded convex planar domain \(K\) write \(A(K)\) for area and \(P(K)\) for perimeter. Let
\[
 F_\alpha(K)=A(K)\lambda_1(K;\alpha/P(K)).
\]
This is scale invariant. Freitas–Laugesen [Conjecture 1, arXiv:1811.05573v2 p. 2](https://arxiv.org/pdf/1811.05573v2#page=2), equivalently Laugesen [Conjecture D, §3, p. 9](https://arxiv.org/pdf/1905.07658#page=9), says that the disk minimizes \(F_\alpha\) for every real \(\alpha\) among bounded convex planar domains.

**Theorem.** For every \(\alpha<0\) the infimum of \(F_\alpha\) over smooth positively curved convex domains is \(-\infty\). For positive \(\alpha\) there is an explicit interval \(0<\alpha<\alpha_*\) throughout which smooth positively curved convex domains beat the disk. Here \(\alpha_*\) is the unique positive solution of
\[
 F_{\alpha_*}(\mathbb D)=\alpha_*/2
\]
for the unit disk \(\mathbb D\); equivalently \(\alpha_*=2\pi x_*^2\) where \(x_*\in(0,j_{0,1})\) is the unique zero of \(xJ_0(x)-J_1(x)\).

More precisely, fix \(\alpha>0\) and normalize \(A(K)=1\). Let \(L\) denote the diameter and \(w_*\) the largest length of a fiber perpendicular to a chosen diameter segment. Uniformly as \(L\to\infty\),
\[
 F_\alpha(K)=\frac{\alpha}{L w_*}+O_\alpha(L^{-1/2}),
 \qquad 1\le Lw_*\le2 .
 \tag{1}
\]
In particular the exact lowest possible escaping limit is \(\alpha/2\). At \(\alpha=\alpha_*\) this coincides with the disk; for \(\alpha>\alpha_*\) it is strictly higher, so in that regime a bounded convex minimizer exists. These facts do **not** settle global disk optimality at or above \(\alpha_*\), or whether values below \(\alpha/2\) occur in the other positive regime.

**Prior/scope.** Freitas–Laugesen Theorem A and (2) give the *upper* bound \(F_\alpha<\alpha\), approached by collapsing rectangles. The original sources note nonconvex spike examples and discuss attractive asymptotics for a fixed smooth domain as \(\alpha\to-\infty\). The present examples keep the parameter fixed and vary the convex domain. The separated attractive-sector test is classical; see [Kielty, *Degeneration of the spectral gap with negative Robin parameter*](https://onlinelibrary.wiley.com/doi/full/10.1002/mana.202200121) in the distinct spectral-gap problem. Here it is the perimeter-scaled first eigenvalue and area-one normalization that yield the result. Targeted searches on the exact conjecture and thin convex Robin spectra did not locate these fixed-perimeter-parameter counterexamples or the uniform escape law.

## 1. Positive parameter: all escaping planar convex bodies

Use coordinates with the endpoints of a diameter at \((0,0),(L,0)\). Projection to \(x\) is \([0,L]\) since any point outside this projection would have distance greater than \(L\) to the opposite endpoint. Every \((x,y)\in\overline K\) satisfies \(|y|\le2/L\) because the triangle formed with the diameter endpoints has area \(L|y|/2\le1\). The boundary graphs \(y_+(x)\), \(y_-(x)\) are concave and convex respectively, with positive fiber width \(w=y_+-y_-\) in the interior. The width is concave. Since \(\int_0^Lw=1\), we have \(1\le Lw_*\); integrating the triangular lower bounds from a maximizer to each endpoint gives \(Lw_*/2\le1\). Also
\[
 2L\le P(K)\le 2L+8/L
 \tag{2}
\]
by projection or the two boundary paths for the lower bound, and perimeter monotonicity under convex inclusion in the enclosing rectangle for the upper bound.

Put \(\beta=\alpha/P(K)>0\). On each vertical fiber of width \(w\), drop the nonnegative horizontal derivative part, and replace the boundary graph length factors \(\sqrt{1+(y_\pm')^2}\) by 1 for the lower bound. Any vertical end terms are nonnegative as well. The resulting Rayleigh numerator is at least the integral of the one-dimensional Robin numerator over the fibers. One can first use smooth functions on \(\overline K\) and then pass by \(H^1\) density and the Lipschitz trace. On an interval of width \(w>0\) with common positive Robin parameter \(\beta\), the first eigenvalue equals \(v^2/w^2\), where \(0<v<\pi\) and \(v\tan(v/2)=\beta w\), from the positive even eigenfunction. Thus it is \((2\beta/w)(1+O(\beta w))\) uniformly as \(\beta w\to0\). Here \(\beta w\le C_\alpha L^{-2}\) on all fibers, so
\[
 \lambda_1(K;\beta)\ge (2\beta/w_*)(1-O_\alpha(L^{-2})).
 \tag{3}
\]

For the reverse bound choose a maximizing \(x_*\) of \(w\), and move from it toward the farther endpoint, at distance at least \(L/2\). In the band at longitudinal distances \(\sqrt L\) to \(2\sqrt L\) from \(x_*\) in this direction, all points are at least \(\sqrt L\) from both projection endpoints for large \(L\); concavity gives \(w\ge(1-4L^{-1/2})w_*\) there. The slopes of both boundary graphs are bounded by \(C L^{-3/2}\) almost everywhere in this band, by convex/concave secants over distance \(\sqrt L\) and \(|y_\pm|\le 2/L\). Take \(u(x,y)=f(x)\) with a fixed nonzero smooth bump rescaled to this band. The gradient quotient is \(O(L^{-1})\) by the uniform ratio of widths on its support and \(x\)-length \(\sqrt L\). The boundary quotient is at most \((2\beta/w_*)(1+O(L^{-1/2}))\), using the explicit wall graph lengths and the lower width on the band. Together with (2) and (3) this proves (1), with uniform constants for fixed \(\alpha\).

The lower escaping limit \(\alpha/2\) is attained by long isosceles triangles
\[
 K_L=\{(s,y):0<s<L,\quad |y|<s/L^2\},\qquad A(K_L)=1.
 \tag{4}
\]
Indeed the same fiber lower bound and band test apply directly along their symmetry axis, with projection length \(L\), widest fiber \(2/L\) at the base, and \(P(K_L)=2L\sqrt{1+L^{-4}}+2/L\). No equality of the symmetry-axis length with the actual diameter is needed. In fact each limit in \([\alpha/2,\alpha]\) is realized by replacing the triangular fiber profile by the affine interpolation of \(a/L,b/L\) with \(a+b=2,\ 0\le a\le b\), using the same estimates along the axis.

## 2. Comparison with the disk and compactness above the threshold

For the fixed unit disk \(F_\alpha(\mathbb D)=\pi\lambda_1(\mathbb D;\alpha/(2\pi))\). It vanishes at zero, has derivative one there by the constant normalized Neumann ground state, and is bounded above for \(\alpha>0\) by the Dirichlet eigenvalue times \(\pi\). It is strictly concave: equality in the concavity inequality for two different parameters would make a ground state at their intermediate parameter minimize both endpoint affine forms, hence satisfy both endpoint Robin equations. Its boundary value and outward derivative would both vanish. The disk ground state is radial by simplicity and rotational symmetry, and uniqueness of the radial ODE at radius 1 excludes this. Consequently \(F_\alpha(\mathbb D)/\alpha\) is strictly decreasing for positive \(\alpha\), from 1 to 0, and crosses \(1/2\) exactly once. For the Bessel characterization, the positive radial eigenfunction at positive \(\beta\) is proportional to \(J_0(xr)\), \(x\in(0,j_{0,1})\) and \(\beta=xJ_1(x)/J_0(x)\); equality \(F_\alpha(\mathbb D)=\alpha/2\) is precisely \(\beta=x^2\).

For each \(0<\alpha<\alpha_*\), (4) has strict advantage over the disk for all sufficiently large \(L\). For \(\alpha>\alpha_*\), any minimizing sequence of area-one domains has bounded diameter: otherwise a subsequence with escaping diameter would have limit inferior at least \(\alpha/2>F_\alpha(\mathbb D)\), contrary to using the disk as a competitor. After translations, Blaschke compactness gives a Hausdorff-convergent subsequence with area-one convex limit. Perimeter and the first Robin eigenvalue with coefficient \(\alpha/P(K)\) converge, by convex-domain continuity recalled in §4. Hence the infimum is attained in the convex class at such \(\alpha\).

## 3. Negative parameter: the same triangles give \(-\infty\)

Use (4) at fixed \(\alpha<0\) and \(\beta=\alpha/P(K_L)\). Its half-angle at the apex satisfies \(\sin\theta=L^{-2}/\sqrt{1+L^{-4}}\). Put \(\kappa=-\beta/\sin\theta>0\) and take \(u(s,y)=e^{-\kappa s}\) in the Rayleigh quotient. Its Laplacian is \(\kappa^2u\). On each sloping side the outward normal has \(s\)-component \(-\sin\theta\), so \(\partial_\nu u+\beta u=(\kappa\sin\theta+\beta)u=0\). On the base \(s=L\), it equals \((\beta-\kappa)u<0\). Integration by parts on the triangle gives
\[
 F_\alpha(K_L)=\lambda_1(K_L;\beta)
 \le -\kappa^2+
 \frac{\int_{s=L}(\beta-\kappa)u^2\,dS}{\int_{K_L}u^2}
 \le -\kappa^2 \sim -\frac{\alpha^2}{4}L^2 .
\]
Here the asymptotic belongs to the displayed upper bound; no lower asymptotic of the eigenvalue is needed. The normalization \(A=1\) and \(P(K_L)\sim2L\) are part of the computation. Thus the infimum is \(-\infty\) for each fixed negative \(\alpha\).

## 4. Smooth positively curved witnesses and continuity

A convex body with interior is a Hausdorff limit of \(C^\infty\) positively curved bodies: average its support function under smooth kernels of rotations near the identity, and add supports of arbitrarily small balls. Area and perimeter converge; rescale to area one if needed.

For clarity the relevant Robin continuity also holds with negative and varying parameters. For Hausdorff convergent full-dimensional convex bodies, choose a common interior origin and radial pullbacks from the unit disk. They and their inverses are uniformly Lipschitz; radial factors converge uniformly and angular derivatives almost everywhere by local uniform convergence of the convex homogeneous gauges and differentiability almost everywhere. Thus the Jacobians of volume converge uniformly, those of boundary boundedly almost everywhere, and the uniformly elliptic gradient-energy matrices converge boundedly almost everywhere. The matrices give lower semicontinuity for weak gradients by testing the quadratic form against fixed dual vectors in \(L^2\). For bounded varying coefficients \(\beta\), the compact trace gives strong \(L^2\) boundary convergence, and the fixed-disk trace interpolation bound absorbs the negative trace term into half the elliptic energy plus a fixed \(L^2\) multiple. Consequently fixed test functions and the compactness of normalized ground states give the two min–max inequalities and continuity, including with \(\beta_j=\alpha/P(K_j)\to\alpha/P(K)\). This is the same pullback as in §3 of the companion Robin concavity proof, with this trace absorption added for the attractive case. Each strict disk comparison and each arbitrarily low negative value therefore persists on smooth positively curved domains.