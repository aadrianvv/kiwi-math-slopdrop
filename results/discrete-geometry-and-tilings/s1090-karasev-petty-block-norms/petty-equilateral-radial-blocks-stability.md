# Petty simplices in radial block norms and in their open neighborhoods

Research draft, 17 December 2026. Independent audit and final primary-priority clearance pending.

**Theorem.** Fix finite \(p\ge2\), positive integers \(n_i\) with \(n=\sum_i n_i\), and \(1\le q_i\le p\). On \(\prod_i(H_i\times\mathbb R)\), where \(H_i=\mathbb R^{n_i-1}\) is Euclidean, put
\[
 \|(v_i,t_i)_i\|=\left(\sum_i(\|v_i\|_2^{q_i}+|t_i|^{q_i})^{p/q_i}\right)^{1/p}.
\]
There is an affinely independent equilateral set of \(n+1\) points. If all \(q_i>1\), this particular simplex is regular in the sense that its full distance constraint map has surjective differential. Consequently the Petty lower bound holds for **every norm sufficiently close** to this norm, with no block hypotheses on the perturbed norm. In particular all \(\ell_p\)-sums of arbitrarily many Euclidean blocks satisfy Petty for every finite \(p\ge2\), as do nearby norms. This is a lower bound, not a Kusner upper bound.

## 1. The simplex construction

Let \(R=2^{-1/p}\). For every \(i\) choose a unit-edge regular simplex with \(n_i\) vertices \(v_{i,a}\) centered at zero in \(H_i\). Its radius is \(r_i=\sqrt{(n_i-1)/(2n_i)}<1/\sqrt2\le R\). For \(n_i=1\) take its single point to be zero. Set \(s_i>0\) by \(r_i^{q_i}+s_i^{q_i}=R^{q_i}\). Let \(x_{i,a}\) be supported on block \(i\), with coordinate \((v_{i,a},s_i)\) there. Within a block their distances are one, and across blocks the \(p\)-th power of their distance is \(R^p+R^p=1\).

For \(u\ge0\) define
\[
 F_i(u)=\left(r_i^{q_i}+(s_i+u)^{q_i}\right)^{p/q_i}-u^p .
\]
This is continuous, starts at \(1/2\), strictly increases to infinity, and for \(u>0\) its derivative is at least \(p(s_i+u)^{p-1}-pu^{p-1}>0\). The derivative inequality uses \(p/q_i-1\ge0\); divergence also follows from \(F_i(u)\ge(s_i+u)^p-u^p\). For \(k\in[1/2,1]\) let \(u_i(k)\) be the unique nonnegative solution of \(F_i(u_i(k))=k\). The function \(k+\sum_i u_i(k)^p\) starts at \(1/2\) and ends above 1, so it equals 1 at a unique \(k_*\in(1/2,1)\). Put \(u_i=u_i(k_*)>0\), and take the additional point \(z\) with block coordinates \((0,-u_i)\). Then
\[
 \|x_{i,a}-z\|^p=F_i(u_i)+\sum_j u_j^p=1
\]
for every \(i,a\).

For affine independence consider real coefficients \(c_{i,a},c_z\) of sum zero and with zero vector combination. Their horizontal projections imply that \(c_{i,a}\) is constant as \(a\) varies within each block, since the only relation on its centered simplex vertices is the equal-coefficient relation. Let \(C_i=\sum_a c_{i,a}\). The axial equations give \(s_i C_i=u_i c_z\), and the total coefficient equation then gives \((1+\sum_i u_i/s_i)c_z=0\). Thus all vanish.

## 2. Robustness under arbitrary small norm perturbations

Suppose now \(q_i>1\). The distance-power function \(\|\cdot\|^p/p\) is continuously differentiable, including on vanishing block coordinates: each positive-power summand is differentiable there with zero differential since \(p>1\), and \(\ell_{q_i}\)-sum norms in nonzero blocks are differentiable when \(q_i>1\). We show the differential of the map from the \(n+1\) labeled point positions to the \(\binom{n+1}{2}\) pairwise distance-powers has linearly independent rows. A relation would give symmetric edge stresses \(\omega_{vw}=\omega_{wv}\), with equilibrium equation \(\sum_{w\ne v}\omega_{vw}\nabla(\|\cdot\|^p/p)(v-w)=0\) at each vertex \(v\).

At \(x=x_{i,a}\), let \(\mu=\omega_{xz}\). For \(j\ne i\) project the equation onto the axis of block \(j\). No within-block term contributes; the gradients on terms from block \(j\) have common axial component \(-A_j\), where \(A_j=R^{p-q_j}s_j^{q_j-1}>0\). The term from \(z\) has component \(B_j=u_j^{p-1}>0\). Therefore
\[
 A_j\sum_b\omega_{x,x_{j,b}}=B_j\mu \qquad(j\ne i).
\]
On the block \(i\) axis the corresponding components are \(A_i\) for every different group, zero for its own group, and \(A_i'=(r_i^{q_i}+(s_i+u_i)^{q_i})^{(p-q_i)/q_i}(s_i+u_i)^{q_i-1}>0\) for the term from \(z\). The equation becomes
\[
 \left(A_i'+A_i\sum_{j\ne i} B_j/A_j\right)\mu=0.
\]
Thus every stress incident to \(z\) is zero, and all cross-block weight sums at each vertex are zero.

Next project at \(x_{i,a}\) onto the horizontal part \(H_j\) for \(j\ne i\). When \(n_j>1\), the only contributing terms now have horizontal components proportional to \(-v_{j,b}\) with the same positive coefficient \(R^{p-q_j}r_j^{q_j-2}\). The zero relation and the already-zero sum imply each such stress vanishes, by affine independence of the simplex in \(H_j\). For \(n_j=1\) the zero sum is already the individual equation. What remains at every \(x_{i,a}\) is the equation from its own group only. The within-group gradient is \(v_{i,a}-v_{i,b}\) since the difference has unit Euclidean length entirely in \(H_i\). These vectors form a basis of \(H_i\), so the remaining stresses vanish. This also works with a single block, where the block \(i\) axis directly kills the apex stress.

Choose an affine slice through this configuration of dimension \(\binom{n+1}{2}\) on which the differential is invertible. The inverse function theorem supplies a neighborhood and a continuous inverse to the unperturbed distance-power map on a closed small ball around the all-ones vector. All configurations in this inverse image may be chosen affinely independent, by openness and compactness. If a new norm is uniformly sufficiently close to the old one on its unit sphere, the new distance-power map on this compact inverse image differs uniformly little from the old map. In the ball coordinates the new map is \(y\mapsto y+e(y)\), with \(\sup\|e(y)\|\) strictly less than the radius. The continuous correction \(y\mapsto \mathbf 1-e(y)\) is a self-map of the ball, so Brouwer gives a solution at distance vector \(\mathbf1\). No differentiability of the perturbed norm is required. After identifying spaces by a linear isomorphism and scaling, this also states an open neighborhood in Banach–Mazur distance.

## 3. Prior and limits

The Petty lower bound for arbitrary normed spaces is the \(n+1\) problem explicitly formulated in [Frankl (2022), Conjecture 1.1](https://link.springer.com/article/10.1007/s00454-020-00272-2). The \(\ell_p\)-sums of Euclidean spaces here are the exact spaces studied for upper bounds by [Chen–Gui–Tang–Xiong (2022), §1.3](https://arxiv.org/pdf/2009.12512#page=3), who do not state the general lower bound proved here. The [2026 \(L_p\) preprint](https://www.preprints.org/manuscript/202610.2426) claims the stronger result for arbitrary finite-dimensional \(L_p\) subspaces for \(2\le p\le4\), and explicitly leaves \(p>4\) open. The \(\ell_p\)-sum of Euclidean blocks embeds isometrically into \(L_p\) by Gaussian linear forms on disjoint components, so that range for the pure Euclidean-block case is covered by their claim. The claimed contribution here is the explicit \(p>4\) scope, radial block mixing and the open neighborhoods via the stress computation. [Swanepoel–Villa (2013)](https://arxiv.org/abs/1109.5063) address maximal equilateral-set sizes in neighborhoods of \(\ell_p^n\); our neighborhood centers include all of the stated radial block norms, not just scalar \(\ell_p^n\). More general \(L_p\) subspaces for \(p>4\), unconditional norms, and the regime \(p<2\) are not asserted. [Xiong (2026)](https://arxiv.org/abs/2609.14794) disproves the **upper** \(n+1\) Kusner prediction for fixed \(p>4\) in sufficiently large dimensions, entirely compatible with this Petty lower theorem. The independent heuristic of a rank-one near-\(\ell_\infty\) representation of distance matrices was not a new result: [Chalmers–Ziegler (2026), Theorem 2](https://arxiv.org/pdf/2610.13983#page=5) already prove the sufficiently large finite \(p\) fixed-dimension exact upper bound.
