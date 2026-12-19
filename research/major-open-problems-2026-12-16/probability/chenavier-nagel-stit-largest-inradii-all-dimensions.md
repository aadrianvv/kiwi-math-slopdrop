# Largest STIT inradii: the Chenavier–Nagel conjecture in every dimension

[Chenavier–Nagel, *Extremes* 22 (2019), 571–598](https://doi.org/10.1007/s10687-019-00356-0), [Theorem 1.1 and §6](https://www-lmpa.univ-littoral.fr/~chenavier/A8_stit.pdf#page=23), proved the planar Poisson limit for the number of exceedances of the true cell inradius, and conjectured its extension to higher dimensions. Their $d=2$ result, including a quantitative total-variation rate, is prior. [Otto, EJP 28 (2023), doi:10.1214/23-EJP1049](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-28/issue-none/Extremal-behavior-of-large-cells-in-the-Poisson-hyperplane-mosaic/10.1214/23-EJP1049.full), proves marked inradius limits in all dimensions for the *Poisson hyperplane mosaic*, whose cell law agrees with STIT only marginally; it does not give the needed joint STIT limit. Targeted searches did not locate the following all-dimensional STIT result. The mechanism here uses the actual independent descendant processes after a very early time, not an assumed independence of neighboring cells or a quantitative mixing result.

**Theorem.** Fix $d\ge2$ and $t>0$. Use the stationary isotropic STIT $Y_t$ on $\mathbb R^d$, with the convention that the isotropic splitting hyperplane measure $\Lambda$ satisfies $\Lambda([B(0,r)])=2r$. Write $\gamma_t$ for its cell intensity. Fix a convex observation body $W$ of volume one and put $R_\rho=(\rho/\gamma_t)^{1/d}$, $W_\rho=R_\rho W$. For the cells $C$ of $Y_t$, write $z(C)$ for the true incenter and $r(C)$ for the true inradius. Then
$$
\sum_{C:\,z(C)\in W_\rho}
  \delta_{(z(C)/R_\rho,\,2t\,r(C)-\log\rho)}
\ \Rightarrow\
\operatorname{PPP}(\mathbf1_W(x)\,dx\,e^{-u}\,du).
\tag{1}
$$
This includes simultaneous counts over spatial and height windows with null boundaries and upper-tail counts: for each fixed $u$ the number of marks $>u$ tends to Poisson$(e^{-u})$. The largest mark tends to standard Gumbel, and all fixed upper order statistics jointly have the corresponding Poisson order law. This is the original planar normalization when $\gamma_t=t^2/\pi$. We do not claim their planar rate or any result here about the smallest STIT inradii.

## 1. One-cell and two-ball bounds

Write $[K]$ for hyperplanes meeting a compact $K$, and take $\Lambda$ as the push-forward of the product of uniform probability on $S^{d-1}$ with Lebesgue measure on the offset line. This gives the stated $2r$ normalization; parallel normals related by sign are not added a second time. We use standard STIT construction and spatial consistency as in [Schreiber–Thäle, §2](https://arxiv.org/pdf/1103.3958#page=4): in a bounded window, cells split at rate $\Lambda([C])$ by a hyperplane sampled from the normalized restriction to $[C]$, and conditional on the tessellation at time $s$, the future descendants of its distinct cells are independent. If a smaller convex window lies inside a cell at time $s$, the future restriction there has exactly the STIT law started in that smaller window. All uses may therefore be made in bounded windows large enough to include the specified tests.

At time $q>0$ the typical cell, with its center translated to the origin, has the Poisson hyperplane typical-cell law for intensity measure $q\Lambda$, by [Schreiber–Thäle, Theorem 1 / Corollary 1](https://arxiv.org/pdf/1103.3958#page=10). Its incenter is a.s. unique and its inradius is exponential of rate $2q$ by [Schneider–Weil, Theorem 10.4.6](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=497) and [Theorem 10.4.8](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=501) (the isotropic case). Equivalently, conditional on inradius $r$, the cell lies in $r\Delta$ where the a.s. bounded tangent simplex $\Delta$ has a distribution independent of $r$ and $q$ by Theorem 10.4.6. For fixed $u$, $v=(\log\rho+u)/(2t)$, and $g$ a positive power of $\rho$, it follows uniformly for $q\in[t-o(1),t]$ that
$$
\Pr\{\operatorname{diam}C>g\mid r(C)>v\}=o(1).
\tag{2}
$$
For instance, condition on $r\le\sqrt g$ (the exponentially distributed radius violates this with conditional probability $\le e^{-2q(\sqrt g-v)}$); then $\operatorname{diam}\Delta>\sqrt g$ is necessary. Cell intensity scales as $\gamma_q=\gamma_1q^d$ by dilation of the construction. Uniqueness of the incenter then holds a.s. for all cells by Campbell, or by the no-atomic-direction general position property.

A finite deterministic ball of radius $r$ initially wholly in some cell survives unsplit over elapsed time $q$ with probability $e^{-2qr}$. Until hit it stays in one current descendant cell, and every hyperplane meeting it is among that cell's potential splits, so the killing rate is the constant $2r$. The same reasoning gives probability $e^{-s\Lambda([K])}$ that a fixed convex $K$ remains unhit at time $s$ when the process starts; starting in a window containing $K$ and using consistency proves it also in whole space.

For two balls of radius $r$ with center displacement $h$ and $|h|\ge2r$, their simultaneous conditional survival over duration $q$ is bounded by
$$
\exp\{-q\,\Lambda([B_1]\cup[B_2])\}
\le e^{-2qr(1+\zeta_d)},\qquad
\zeta_d=\int_{S^{d-1}}|\langle w,e_1\rangle|\,d\sigma(w)>0.
\tag{3}
$$
Indeed, until a killing hit, if they are in the same cell the rate of that hit is the union hyperplane measure, and when they are in different cells the combined rate is $4r$, at least the union rate. This conditional lower hazard bound gives the first inequality by the survival differential inequality, independently of any separating cuts. For a fixed normal $w$, the union of the two offset intervals has length $2r+\min(2r,|\langle w,h\rangle|)$, at least $2r(1+|\langle w,h/|h|\rangle|)$, proving the second. Touching configurations are harmless. If a test ball was already hit in a conditioned early tessellation, its future survival to the final tessellation is impossible instead.

## 2. Early tessellation, good blocks, and losses

Fix the smallest height $u$ that will be tested in (1). Choose constants
$$
0<a<b<b'<\min(1/d,\zeta_d/(2d)),\qquad
s=\rho^{-b},\quad L=\rho^a,\quad H=\rho^{b'},\quad g=\rho^{a/2}.
$$
Partition the observation window into full translates $B$ of cubes of side $L$ on the fixed $L$-grid, discarding the outer boundary remainder. Call a block good if it is in the interior of a single cell at time $s$ (boundary tangencies have probability zero). For each remaining block keep only true final cells completely in the block interior, with incenter at distance $>g$ from its boundary and inradius above $v$. These kept cells lose none of the desired extremal cells with probability $1-o(1)$, for the following reasons.

* The discarded outer layer and the internal $g$-collars occupy $o(\rho)$ deterministic volume, by $L=o(R_\rho)$ and $g=o(L)$. The expected number of exceedance centers there is $\gamma_t e^{-2tv}o(\rho)=o(1)$. The same is true if spatial-test boundaries (bounded Borel sets of Lebesgue-null boundary in the rescaled window) are included among the discarded layers.
* By (2) and the typical-cell first moment, the expected number of exceedances anywhere in $W_\rho$ with diameter $\ge g$ is $o(1)$. Every remaining cell whose center is in the core of a good block is automatically a *complete* interior cell there, since all its points are no further than its diameter from its incenter.
* To bound losses in bad blocks, round every incenter to its nearest point of the unit lattice, within $D=\sqrt d$ (choose any deterministic tie rule), and put $r_0=v-D>0$. A cell with inradius $>v$ then contains the ball of radius $r_0$ at the rounded site. Distinct inball centers in distinct cells are separated by $>2v$, so this rounding is injective on the exceedance cells for large $\rho$. Conditional on the entire early tessellation, each deterministic lattice ball survives with probability at most $e^{-2(t-s)r_0}=O(1/\rho)$, using the single-ball fact (and zero probability if already cut). The status of a block as bad is known under that conditioning; its possible rounded sites are in the fixed $D$-enlargement and number $O(L^d)$. Since a fixed block is bad with probability $1-e^{-s\Lambda([B])}=O(sL)$ and there are $O(\rho/L^d)$ blocks, the expected number of lost exceedances in bad blocks is $O(sL)=o(1)$. In particular no independence of the bad-block event and the final exceedance was used.

With probability $1-o(1)$, all early cells containing at least one good block have diameter at most $H$. It suffices to inspect the zero cell at the center of each fixed block. The STIT zero-cell law agrees with the Poisson hyperplane zero-cell law at the same time (either by the typical-to-zero-cell relation [Schneider–Weil, Theorem 10.4.1](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=493), or directly by the convex capacity identity above). Its diameter tail is at most $C_d e^{-c_d s H}$: in a finite angular cover, require at least one hyperplane in each of finitely many fixed positive-measure normal patches with outward offset from the block center between 0 and a fixed small multiple of $H$. The halfspaces then trap the zero cell in the ball of radius $H/2$ about the center. A union bound over polynomially many block centers works since $sH\to\infty$ as a power.

## 3. Conditional law of rare descendants and marked limit

Conditional on all early cells, group the kept counts by the early cell containing each good block. The group counts are independent by STIT branching. A good block has the marginal residual law of duration $q=t-s$ simply by spatial consistency; its complete interior cells are precisely the final whole-space cells that lie completely inside it. In particular for any fixed threshold $u_j\ge u$, replacing $v$ by $v_j=(\log\rho+u_j)/(2t)$, the conditional mean in a good block is
$$
m_j=\gamma_{t-s} L^d e^{-2(t-s)v_j}(1+o(1))
\sim \gamma_t L^d\,e^{-u_j}/\rho .
\tag{4}
$$
For the first equality, the full stationary residual count with center in the block core has exact mean $\gamma_{t-s}(L-2g)^d e^{-2(t-s)v_j}$; the error from a cell not complete in the block is at most that quantity times the probability in (2). The second equality uses $s\log\rho=o(1)$. Since the volume fraction of good blocks tends to one in probability by the bad-block expectation, the sum of conditional means tends to $e^{-u_j}$, or to $|A|e^{-u_j}$ when only blocks fully inside a specified $R_\rho A$ with null boundary are counted. The maximum group mean is $O(H^d/\rho)=o(1)$ on the early diameter event, by (4) and disjointness of blocks in that group.

Write $Z_G$ for the kept count at the smallest threshold $v$ in a group $G$. On the early diameter event the conditional total of second factorial moments tends to zero:
$$
\sum_G\mathbb E[Z_G(Z_G-1)\mid Y_s]
\le C \rho H^d\,e^{-2(t-s)r_0(1+\zeta_d)}
=O(H^d \rho^{-\zeta_d/2})=o(1).
\tag{5}
$$
Indeed, round as before. Each group gives ordered pairs of distinct lattice sites within distance $H+2D$, and all first sites lie in a bounded-width enlargement of $W_\rho$, giving at most $C\rho H^d$ candidate pairs over all groups. To see the count without any group multiplicity, for each first site in an actual kept pair its radius-$r_0$ ball must be contained in that group's early cell, so at most one group can admit that site (otherwise the positive-volume ball would belong to interiors of two disjoint early cells). The two rounded sites in such an event are separated by at least $2v-2D=2r_0$, so (3) bounds each conditional pair probability. Since $s\log\rho=o(1)$, its exponential factor is $O(\rho^{-1-\zeta_d/2})$. The chosen $b'$ gives (5).

For any finite family of disjoint spatial/height rectangles, use differences of the tail means in (4) for the corresponding categories, and use (5) at the common smallest threshold. Conditional on $Y_s$ their joint characteristic function is a product over the groups. In each factor the constant and linear terms are $1+\sum_j(e^{i\theta_j}-1)\mathbb E[Z_{G,j}\mid Y_s]$ (exact when the group score is 0 or 1). The absolute error is bounded by a fixed multiple of its second factorial moment. The maximum group mean tends to zero in probability, the summed errors tend to zero in probability by (5), and the sums of category means tend to the limiting masses. Hence the conditional product tends in probability to the characteristic function of independent Poisson variables of those masses. Boundedness gives the same unconditional convergence. The losses in §2 do not affect it. Campbell's first moment bounds on compact height windows (and the exact bound $e^{-U}$ on marks $>U$) give tightness and upgrade these rectangle counts to (1), including upper-tail convergence and all fixed upper order statistics.