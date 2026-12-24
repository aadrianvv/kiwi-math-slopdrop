# The logarithmic and strong-cusp regimes for the closed simplicial median

Research proof, 18 December 2026. Independently checked within the project; not externally refereed. This is the low-exponent counterpart of [the radial density phase diagram above exponent one](simplicial-median-radial-density-phase-diagram.md), in the same Arcones–Chen–Giné / Deza deepest-point project, not another problem count.

## 1. Statement

Use the notation and radial \(C^2\)-off-center assumptions of that phase diagram, but now take \(0<\alpha\le1\), so \(f(y)=F(|y|)\sim c|y|^{\alpha-d}\) at zero, with the same two derivative bounds and integrability away from zero. Fix \(d\ge2\), \(m=d+1\), and \(B=m(1-2^{-d})\). All simplices are **closed**, and the median maximizes over the ambient space. Put
\[
 a(r)=
 \begin{cases}
  r^\alpha,&\alpha<1,\\
  r\log(1/r),&\alpha=1,
 \end{cases}
 \qquad \sqrt n\,a(r_n)=1
\]
(using the root \(r_n\to0\) when \(\alpha=1\)). Thus \(r_n=n^{-1/(2\alpha)}\) for \(\alpha<1\), and \(r_n\sim2/(\sqrt n\log n)\) for \(\alpha=1\).

Write \(\sigma\) for uniform probability on \(S^{d-1}\), \(\Phi_\alpha(s)=\operatorname{sgn}(s)|s|^\alpha\), and let
\[
 K_\alpha=
 \begin{cases}
  \displaystyle\frac{2c}{\alpha}\int_{\mathbb R^{d-1}}
                (1+|z|^2)^{(\alpha-d)/2}\,dz,& \alpha<1,\\[4pt]
  c(d-1)|S^{d-1}|\displaystyle\int |u_1|\,d\sigma(u),&\alpha=1 .
 \end{cases}
\]
These constants are finite and positive. Define the centered angular test functions
\[
 \ell_h(u)=d\,2^{-d}K_\alpha\int\operatorname{sgn}(w\cdot u)
                                \Phi_\alpha(w\cdot h)\,d\sigma(w),
 \qquad
 D=\binom m2\,2^{-d}K_\alpha^2\int |w_1|^{2\alpha}\,d\sigma(w).
\]
Let \(\mathcal Z(h)=m\mathbb W(\ell_h)\), where \(\mathbb W\) is isonormal on the mean-zero \(L^2(\sigma)\) space. This is a continuous odd Gaussian field, positively homogeneous of degree \(\alpha\). Its restriction to the unit sphere has almost surely a unique maximizing direction \(V\), with maximum \(Z>0\).

For any measurable choice of closed deepest point \(\widehat x_n\) there is joint convergence
\[
 \left(\frac{\widehat x_n}{r_n},\ n(M_n-D_n(0))\right)
       \ \Longrightarrow\
 \left(\left(\frac{Z}{2D}\right)^{1/\alpha}V,\ B+\frac{Z^2}{4D}\right).       \tag{1}
\]
With probability tending to one every maximizer is an observation. Gains are uniformly integrable, so the expected proportion obeys
\(\mathbb E M_n=2^{-d}+n^{-1}(B+\mathbb E Z^2/(4D))+o(n^{-1})\). For \(\alpha=1\), put \(\kappa=c(d-1)|S^{d-1}|\); the location in (1) is \((d/\kappa)G\), \(G\sim N(0,I_d/d)\), and \(Z^2/(4D)\sim \lambda_d\chi_d^2\) with the same \(\lambda_d\) as in the baseline. For \(\alpha<1\) the location is nonnormal, with stretched-Gaussian radial log tail of order \(R^{2\alpha}\). Nonsingular affine images preserve the corresponding results.

This concerns a singular-density regime outside [Arcones–Chen–Giné, Theorem 3.1 / Remark 3.4](https://doi.org/10.1214/aos/1176325637); it is not a priority claim for their smooth normality theorem. The gain extends the asymptotic answer to [Deza–Huang–Stephen–Terlaky Question 5.5](https://www.sfu.ca/~tstephen/Papers/csd.pdf#page=17) in these radial families. [Dümbgen (1992)](https://www.sciencedirect.com/science/article/pii/016771529290075G) and [Jentsch–Nagy–Wendler (2026)](https://arxiv.org/html/2608.11131v1) study depth processes or fixed-query depth; targeted searches did not locate the singular-center maximizer law (1).

## 2. Angular signed limits and an explicit covariance kernel

Let \(p_x\) be the angular law of \(X-x\), and push signed ambient measures forward by radial direction. For \(\alpha<1\), uniformly on bounded \(h\)-sets,
\[
 \frac{p_{rh}-\sigma}{r^\alpha}\ \longrightarrow\ \mu_h
 \quad\text{in total variation},\qquad
 \mu_h=\operatorname{dir}_*\!\left[c\big(|y+h|^{\alpha-d}-|y|^{\alpha-d}\big)dy\right].        \tag{2}
\]
For the ambient \(L^1\) assertion before pushforward, apply the uniform asymptotic for \(F(rs)/(rs)^{\alpha-d}\) on bounded \(s>0\). On a bounded \(y\)-ball the dominating singular powers at \(0,-h\) have uniformly bounded integrals. For \(|y|>M>2\sup|h|\) and \(r|y|\) inside a fixed small ball, use the derivative estimate to dominate the scaled difference by \(C|y|^{\alpha-d-1}\), whose tail integral is \(O(M^{\alpha-1})\). The remaining ambient tail is \(O(r^{1-\alpha})\) from \(\int |Df|\) outside a fixed smaller ball. This proves uniformity and (2); in particular \(\mu_h\) has total mass zero.

For \(\alpha=1\), the same total variation conclusion uses \(a(r)=r\log(1/r)\) and \(\mu_h(du)=-\kappa(h\cdot u)d\sigma(u)\). Indeed first discard the ambient ball of radius \(Cr\) (mass \(O(r)\) uniformly over bounded translations \(rh\)), with \(C>\!2\sup|h|+1\). Taylor expansion outside it, using \(\int_{|y|\ge r}|D^2f|=O(r^{-1})\), has total remainder \(O(r)\). Upon angular pushforward the derivative term is \(r|S^{d-1}|(h\cdot u)\int_{Cr}^\infty t^{d-1}F'(t)\,dt\) relative to \(\sigma\). Integration by parts gives the coefficient \(-(d-1)c\log(1/r)+o(\log(1/r))\); the lower-end boundary term is \(O(1)\) and the upper-end one vanishes by integrability of \(t^{d-1}F(t)\) and its derivative there. Thus (2) holds with \(a(r)\) in both regimes, and, uniformly near zero, \(\|p_x-\sigma\|_{\rm TV}\le C a(|x|)\).

In either case,
\[
 \int\operatorname{sgn}(w\cdot v)\,\mu_h(dv)
             =-K_\alpha\Phi_\alpha(w\cdot h).                            \tag{3}
\]
For \(\alpha<1\), translating the first term of the ambient integral produces the sign difference on the slab between \(w\cdot y=0\) and \(w\cdot y=w\cdot h\). One can translate on a growing ball: the annular error is \(O(R^{\alpha-1})\) and goes to zero. The integral in perpendicular coordinates at signed distance \(t\ne0\) from the plane is \(|t|^{\alpha-1}\int_{\mathbb R^{d-1}}(1+|z|^2)^{(\alpha-d)/2}dz\); integration over the slab proves (3). For \(\alpha=1\) equation (3) follows by rotational symmetry of \(\int v\operatorname{sgn}(w\cdot v)\,d\sigma(v)\).

For two fixed directions and the other \(d-1\) uniform directions, the earlier two-direction containment kernel is
\[
 K(u,v)=2^{-d}\!\left(1-\int \operatorname{sgn}(w\cdot u)
                                     \operatorname{sgn}(w\cdot v)d\sigma(w)\right)
\]
off collinear pairs, with this continuous version used everywhere in integrals. By (3), \(d\int K(u,v)\mu_h(dv)=\ell_h(u)\) and \(\binom m2\iint K(u,v)\mu_h(du)\mu_h(dv)=-D|h|^{2\alpha}\). The exact constant one-direction conditional at spherical center cancels all one-factor terms in the population expansion. Expanding products by (2) then gives
\[
 \rho(rh)-2^{-d}=-D a(r)^2 |h|^{2\alpha}+o(a(r)^2)                     \tag{4}
\]
uniformly on compact \(h\)-sets. In particular \(\rho(x)-\rho(0)\le-c_1 a(|x|)^2\) in a sufficiently small ball, by taking \(h\) on the unit sphere. Uniqueness of the global population maximum and its gap away from that ball follow exactly as in the preceding phase theorem: the perpendicular plane through any nonzero point fails to bisect the spherical measure positive near zero.

## 3. Uniform empirical expansion and scale-tight expectation

Use \(H_x^\circ(y)\) for the first simplex projection after replacing its value at the query vertex \(y=x\) by the value at an arbitrary fixed direction. With distinct observations, the deleted term contributes \(m/n\) times a single mark indicator with amplitude \(1-H_x^\circ(x)=1-2^{-d}+o(1)\) uniformly as \(x\to0\). This is the only change at the query vertex; it is bounded by \(m/n\).

Here is a uniform empirical bound that avoids multiplying a potentially slow \(o(a(r))\) in (2) by an entropy logarithm. Let \(P_n\) be the empirical measure, \(P\) its population law and \(\mathbb G_n=\sqrt n(P_n-P)\). For fixed \(d\) other directions \(v_1,\ldots,v_d\) in general position, origin containment with the direction of \(y-x\) is membership of \(y\) in the translated simplicial cone \(x-\operatorname{cone}(v_1,\ldots,v_d)\). At its vertex one may delete the point if the arbitrarily chosen direction does not satisfy containment. Every law in the angular integrals is absolutely continuous relative to \(\sigma\) and degeneracy of these \(d\) vectors has measure zero even under product signed variations. Thus expand \(H_x^\circ\) by writing every other angular measure as \(\sigma+(p_x-\sigma)\). The term with zero variations is the constant \(2^{-d}\). For a term with \(j\ge1\) variations, the absolute value of its empirical process is at most \(\|p_x-\sigma\|_{\rm TV}^j V_n\), with
\[
 V_n=\sup_C|\mathbb G_n{\bf1}_C|
\]
over translated simplicial cones with the apex optionally deleted. These are described by at most \(d\) linear halfspaces and one singleton deletion; they form a bounded VC class. Thus \(V_n\) has bounded moments of every fixed order by the ordinary symmetrization and entropy bound. This proves in particular the pointwise-in-radius but simultaneous estimate
\[
 |\mathbb G_n H_x^\circ|\le C a(|x|) V_n\quad(x\ \text{small}),            \tag{5}
\]
and terms of order at least two are uniformly \(O(a(r)^2 V_n)\) on \(x=rh\) with bounded \(h\).

For the first-order term, \(d\int K(u_{y-x},v)(p_x-\sigma)(dv)\), replace \(u_{y-x}\) by \(u_y\). The centered empirical process of
\(\{K(u_{y-x},v)-K(u_y,v):|x|\le rK_0,\ v\in S^{d-1}\}\) tends to zero in supremum in probability as \(r\downarrow0\), uniformly in \(n\). To verify this, the base kernel class is bounded VC-subgraph: angular-level tests are \((y-x)\cdot v<t|y-x|\), expressible by sign cases and bounded-degree polynomial inequalities after squaring, with the usual trivial cases outside \([-1,1]\) and the vertex handled separately. Replacing a subgraph threshold by its cosine is a fixed change of the threshold coordinate. The difference class inherits polynomial \(L^2\) entropy, and its envelope is \(C\min(1,rK_0/|y|)\), since spherical angular distance is a metric. That envelope tends to zero in \(L^2(P)\). Conditional empirical chaining with this random metric radius gives the claimed equicontinuity (the same radius argument as in the previous companion, with ordinary Rademachers). The replacement error is therefore \(o_{\Pr}(a(r))\) in \(\mathbb G_n\) units. Finally the total variation error in (2) is \(o(a(r))\) times \(\sup_v|\mathbb G_n K(u_y,v)|=O_{\Pr}(1)\), rather than a separate small-envelope entropy term. Uniformly on compact \(h\)-sets this proves
\[
 \mathbb G_n H^\circ_{rh}/a(r)=\mathbb G_n\ell_h(u_y)+o_{\Pr}(1).          \tag{6}
\]
The angular empirical fields on the right converge locally uniformly in law to \(\mathbb W(\ell_h)\): their finite-dimensional convergence is the i.i.d. CLT, and the tests are uniformly Hölder of exponent \(\alpha\) in bounded \(h\)-sets, so polynomial chaining entropy gives asymptotic equicontinuity and a continuous Gaussian version. The centering is zero by oddness in \(u\).

The canonical Hoeffding remainder again obeys the VC local and global bounds of the spherical baseline (absolute continuity alone is enough): \(\|\sup_x|R_n|\|_q=O(n^{-1})\) and \(n\sup_{|x|\le r}|R_n(x)-R_n(0)|\to0\) in \(L^q\) uniformly in \(n\ge2m\) as \(r\downarrow0\). With (4), (6) and the diagonal, uniformly over each bounded \(h\)-set this gives
\[
 n(D_n(r_n h)-D_n(0))
 =m\mathbb G_n\ell_h(u_y)-D|h|^{2\alpha}
                +B\,{\bf1}_{\{r_n h\in\{X_i\}\}}+o_{\Pr}(1).            \tag{7}
\]
For localization the global uniform \(O_{L^q}(n^{-1/2})\) depth error places all maximizers in the small fixed ball outside probability \(o(n^{-1})\) when \(q>2\). There, on the good event, the improvement is at most
\[
 -c_1 a(|x|)^2 + C a(|x|) V_n/\sqrt n +m/n+2\sup|R_n|.
\]
A maximizer has nonnegative improvement, so \(\sqrt n\,a(|x|)\) is tight. Since \(a(Kr_n)/a(r_n)\to K^\alpha\) and \(a\) is increasing near zero, the \(|x|/r_n\) locations of all maximizers are tight. Optimizing the upper quadratic bounds the gains on the good event by \(C(1+V_n^2+n\sup|R_n|)\), with bounded moments; the expectation on the bad event is at most \(n\,o(n^{-1})\). This proves uniform integrability.

## 4. The deepest-point law and uniqueness

At radius \(r_n\) the mark set fills every fixed compact ball to every fixed positive mesh in probability: for each ball of a finite net the probability for one point is asymptotic to a positive constant times \(r_n^\alpha\), and \(nr_n^\alpha\to\infty\). In the case \(\alpha=1\) the latter is of order \(\sqrt n/\log n\), not bounded. Thus on compact balls the optimized marked part of (7) tends to the maximum of the continuous limiting objective plus \(B>0\). The unmarked maximum is at most that same maximum without \(B\). Tightness and the uniform empirical expansion ensure that with probability tending to one the true maximizers are marks. No independence of the dense marks and the empirical field is required.

For uniqueness of \(V\), write \(e_i(u)=\sqrt d\,u_i\) for the first \(d\) orthonormal spherical harmonics. The projection \(\langle\ell_h,e_i\rangle\) is a common positive constant times \(h_i\) on the unit sphere: integrate \(u_i\operatorname{sgn}(w\cdot u)\) first and then \(w_i\Phi_\alpha(w\cdot h)\), using rotation invariance and their strictly positive axial integrals. Conditional on the Gaussian field orthogonal to each \(e_i\), the maximum over the sphere is a finite convex function of the remaining independent standard Gaussian coordinate \(\mathbb W(e_i)\). This convex function is differentiable except at countably many values; differentiability forces every maximizing direction to give the same coefficient of that coordinate (every optimizing affine function is a supporting line). Applying this for each \(i\) makes the maximizing direction unique. A fixed directional value is nondegenerate, and oddness of the field makes \(Z>0\) almost surely.

Along a direction \(v\), the continuous objective is a quadratic in the nonnegative radius variable \(s=|h|^\alpha\): \(\mathcal Z(v)s-Ds^2\). Hence its unique global maximizer is \((Z/(2D))^{1/\alpha}V\), and its maximal value is \(Z^2/(4D)\). Uniform convergence on compacts, dense marks and tightness now yield (1) by strict separation of this continuous maximizer from compact sets away from it. Taking expectations uses the uniform integrability already shown and \(\mathbb E D_n(0)=2^{-d}\).

At \(\alpha=1\), the angular derivative \(-\kappa h\cdot u\) in (2) gives \(\ell_h(u)=d\kappa c_d h\cdot u\) and \(D=m\kappa^2 c_d/2\) by the baseline angular integration, proving the Gaussian and chi-square assertions. At \(\alpha<1\), let \(s^2>0\) be the common variance of the field on the unit sphere. Its supremum has finite mean by the same chaining entropy. The Gaussian supremum inequality and the lower bound by a single directional Gaussian give \(\log P(Z>t)\sim-t^2/(2s^2)\). Formula (1) therefore gives radial log tail \(-2D^2 R^{2\alpha}/s^2\) to leading order, which is non-Gaussian because \(2\alpha<2\).