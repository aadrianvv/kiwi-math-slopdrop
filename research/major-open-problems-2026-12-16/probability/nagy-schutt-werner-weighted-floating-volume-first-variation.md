# First variation of probability floating bodies, and failure of a universal derivative bound

Research candidate, 19 Dec 2026. **[Nagy–Schütt–Werner, Data depth and floating body (2019), Problem 10](https://arxiv.org/pdf/1809.10925#page=39)** asks for measure analogues of [Propositions 14–15](https://arxiv.org/pdf/1809.10925#page=24). Those give the Schütt–Werner first-variation formula for unweighted convex floating bodies and a universal bound on the derivative of their lost volume in the symmetric case. We prove the weighted first variation without requiring either a smooth depth contour or a Dupin floating body. No finite universal bound for the lost-mass derivative at a fixed depth level exists over smooth symmetric measures, even when their density levels are balls.

Let \(P\) have a strictly positive continuous density \(f\) on \(\mathbb R^d\), \(d\ge2\), with \(f(x)\le C e^{-c|x|}\) (equivalently, for the proof, assume enough integrability so all projection densities are jointly continuous in direction and offset). Let \(C_\delta\) be its closed Tukey depth region and \(\delta_*=\sup_x D_P(x)\). Write \(q_\delta(u)\) for the upper projection quantile defined by \(P(u\cdot X>q_\delta(u))=\delta\), and
\[
 m(u,z)=\int_{u^\perp} f(zu+y)\,d\mathcal H^{d-1}(y)
\]
for the density of \(u\cdot X\). For any locally continuous weight \(g\) and fixed \(\delta_0\in(0,\delta_*)\), choose a bounded set \(\Omega\) containing all \(C_\delta\) for \(\delta\) near \(\delta_0\). Then \(F_g(\delta)=\int_{\Omega\setminus C_\delta}g(x)\,dx\) is continuously differentiable there, and
\[
 F_g'(\delta)=
 \int_{\partial C_\delta}\frac{g(x)}
 {m(\nu(x),\,\nu(x)\cdot x)}\,d\mathcal H^{d-1}(x).
 \tag{1}
\]
Here \(\nu(x)\) is the outer normal at almost every boundary point. Thus \(g=1\) gives the volume derivative, and \(g=f\) gives the derivative of \(P(C_\delta^c)\).

For contrast, given any \(d\ge2\), \(\delta_0\in(0,1/2)\) and \(L<\infty\), there is an even radial, everywhere positive \(C^\infty\) density, strictly decreasing in radius and with Gaussian tail, for which
\[
 \left.\frac d{d\delta} P(C_\delta^c)\right|_{\delta=\delta_0}>L.
 \tag{2}
\]
Since the lost probability is at most one, (2) also rules out any uniform bound for \(\delta F_f'(\delta)/P(C_\delta^c)\) at the prescribed level. This does not exclude estimates under further hypotheses such as log-concavity or bounds involving the actual section densities.

## 1. Radial first variation and continuity

The projected densities are jointly continuous by local orthonormal frames and dominated convergence, and strictly positive. Quantiles are jointly continuous in \(u,\delta\), by the strict monotonicity of each projected distribution and continuity in the parameters, and differentiable in \(\delta\) with
\[
 \partial_\delta q_\delta(u)=-1/m(u,q_\delta(u)).
\]
This derivative is jointly continuous and uniformly bounded on the sphere and compact subintervals of \((0,1)\). The depth region is exactly \(C_\delta=\bigcap_{u\in S^{d-1}}\{x:u\cdot x\le q_\delta(u)\}\), by the defining halfspace infimum and absence of hyperplane mass.

For \(\delta\) near a fixed \(\delta_0<\delta_*\), choose a point \(p\) of depth strictly larger than all the levels in that neighborhood. Then \(q_\delta(u)-p\cdot u\) has a positive uniform lower bound by continuity and compactness, and has a finite uniform upper bound. Thus the translated regions are sandwiched between two fixed positive-radius balls about \(p\). Their radii satisfy
\[
 \rho_\delta(w)=\min_{u\cdot w>0}
       \frac{q_\delta(u)-p\cdot u}{u\cdot w}.
 \tag{3}
\]
Every minimizer has \(u\cdot w\ge c_0>0\) uniformly because \(\rho_\delta(w)\) is bounded above and the numerator bounded below. Restrict (3) to that fixed compact range and obtain a uniform local Lipschitz bound in \(\delta\). At every regular boundary point \(x=p+\rho_\delta(w)w\), the minimizing \(u\) is unique, since each minimizer is an outer normal there. Such \(w\)'s have full spherical measure: convex boundaries are differentiable surface-almost everywhere, and radial parametrization and its inverse are Lipschitz between this boundary and the unit sphere.

At a regular \(w\), any minimizing \(u_t\) for \(\delta+t\) converges to \(u=\nu(x)\) by compactness, continuity and uniqueness at \(\delta\). Bound the difference of the minima by using each endpoint's minimizer in the other endpoint's expression. The uniform continuity of the quantile derivative gives the two-sided derivative
\[
 \partial_\delta \rho_\delta(w)=-[m(u,u\cdot x)\,u\cdot w]^{-1}.
\]
Differentiate the polar integral \(\int_{S^{d-1}}\int_0^{\rho_\delta(w)}g(p+r w)r^{d-1}\,dr\,dw\) by dominated convergence, using the uniform radius and Lipschitz bounds. Since the radial boundary-area element is \(\rho_\delta(w)^{d-1}/(u\cdot w)\,dw\), this proves (1).

If \(\delta_j\to\delta\), work on the full-measure set of rays regular at \(\delta\) and at every \(\delta_j\). The minimizing normals converge to the unique one at \(\delta\) by the same compactness argument, and the radii converge uniformly. Joint continuity of \(m,g\) and uniform bounds again give dominated convergence in the radial expression for (1), proving continuous differentiability. In the case \(g=f\), adding the constant \(P(\Omega^c)\) gives the derivative of the full lost mass.

## 2. Arbitrarily large derivative at a prescribed level

For \(a>0\) small, start with a mixture of uniform probabilities on \(B_a\) and \(B_1\) in \(\mathbb R^d\), centered at zero. Put
\[
 r_a=a\bigl(1-a^{4/(d-1)}\bigr).
\]
The inner ball's projection density at \(r_a\) is
\(\frac{\kappa_{d-1}}{\kappa_d a}(1-r_a^2/a^2)^{(d-1)/2}=O_d(a)\), and its upper cap mass there tends to zero by scaling to the unit ball. The outer ball's upper cap mass tends to \(1/2\), and its projection density there stays bounded and bounded below. For fixed \(\delta_0\in(0,1/2)\), choose the mixture weight of the outer ball so the upper cap mass at \(r_a\) is exactly \(\delta_0\); this weight tends to \(2\delta_0\), so the inner weight is bounded below. The radial probability density at radius \(r_a\) is at least \(c(d,\delta_0)/a\), because \(r_a/a\to1\) and the radial density of the uniform inner ball is \(d r^{d-1}/a^d\).

Make the laws smooth before applying the first variation. At each fixed \(a\), approximate each uniform density by a normalized, smooth nonincreasing cutoff in \(|x|^2\) at its ball radius squared, plus a vanishing positive multiple of \(e^{-|x|^2}\). These densities are radial, Gaussian-tailed and strictly decreasing at every positive radius. Their radial densities at \(r_a\), their one-dimensional projection densities there, and their upper cap masses there converge to those of their respective ball laws by direct evaluation and dominated convergence; \(r_a<a\) is strictly separated from both radial discontinuities for each fixed \(a\). Choose the approximation sufficiently close and retune the two positive weights to preserve the exact cap mass \(\delta_0\). The lower radial-density bound and upper one-dimensional density bound persist.

For this final radial law, all projection quantiles coincide on the unit sphere, so \(C_{\delta_0}=B_{r_a}\). The inverse-quantile derivative gives \(dP(C_\delta^c)/d\delta\) at \(\delta_0\) equal to the radial probability density divided by the projection density, both at \(r_a\). The ratio is at least \(c(d,\delta_0)/a\), yielding (2) as \(a\downarrow0\). A scalar dilation can also put each radial law in covariance-isotropic position without changing the derivative, since depth and the probability of its level sets are affine invariant.

**Priority scope.** The unweighted formula and symmetric lost-volume bound are Schütt–Werner's, reprinted as the two propositions in the source. The radial envelope method is prior: [Huang–Lutwak–Yang–Zhang (2016), Theorems 4.3 and 5.5](https://archive.ymsc.tsinghua.edu.cn/pacm_download/204/8183-huang-Lutwak-Yang-Zhang16Acta.pdf#page=44) handle unweighted variation for general positive Wulff functions, and [Kryvonos–Langharst, Lemma 2.7](https://arxiv.org/abs/2111.10923) give a weighted variant with an initial support function. Formula (1) is the corresponding weighted projection-quantile application, including continuous differentiability for the full interval of nondegenerate levels even if a quantile function is not itself a support function. Weighted floating surface-area asymptotics as \(\delta\downarrow0\), including the work cited there and [Besau–Werner 2026](https://link.springer.com/article/10.1007/s00526-026-03431-0), address a distinct endpoint regime rather than differentiation at every nondegenerate level. A targeted search did not locate the stated general weighted variation or the fixed-level derivative divergence. The counterexample does not apply to uniform measures or assert failure in the symmetric log-concave class.
