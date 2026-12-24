# Exact face constants and weighted missing mass for all block-beta parameters

*Research draft. Independently checked; no external peer review.*

This extends the [exact all-face equivalents](besau-gusakova-thale-block-beta-all-face-exact-constants.md) to all \(\beta_i>-1\), without using a singular section density in any limiting integral. The original [Besau–Gusakova–Thäle Conjectures 5.2 and 5.4](https://arxiv.org/pdf/2411.19163#page=34) ask only for orders in these ranges. For \(\beta_i\ge0\), [Pafis, arXiv:2612.01179, Theorem 1.3](https://arxiv.org/html/2612.01179v1#Thmtheorem1.3) already gives the all-face order through its general log-concave wet-part theorem and the elementary product depth comparison; it does not give these equivalents. For negative betas the [dyadic facet detector and order theorem](besau-gusakova-thale-negative-beta-all-faces-and-missing-volume.md) establish the conjectured orders without the exact constants. We reuse that detector to control the moments needed for the Poisson formula. No weighted facet \(T\)-functional or variance assertion for negative beta is intended.

Use \(q_i,\delta_i,\delta,I,J,\ell,\gamma,A_i,w_i\), the local Poisson law \(\Pi_{z,s_J}\), and its finite anchored star \(N_j(z,s_J)\) exactly as in the two positive-beta companion notes. The constant in their all-face formula is unchanged:
\[
 \mathbb E f_j(P_n)\sim C_j n^\delta(\log n)^{\ell-1},\qquad
 C_j=\frac{\prod_{i\in I}A_i}{(j+1)(\ell-1)!}
       \int_{(0,1)^J}\int_0^\infty z^{\gamma-1}\mathbb E N_j(z,s_J)\,dz
                    \prod_{i\in J}s_i^{-\gamma}w_i(s_i)\,ds_J .
\tag{1}
\]
Every constant is finite and strictly positive. In particular \(\mathbb E\mu_\beta(G\setminus P_n)\sim C_0 n^{\delta-1}(\log n)^{\ell-1}\) by Efron. More generally the exact missing mass for an arbitrary second block-beta test measure, including ordinary Lebesgue volume, is given in §3. These equivalents also hold with independent Poisson sample counts of mean \(n\).

## 1. Local laws at negative beta

For every fixed window the normalized nonnegative densities \(\psi_i^{(\Delta_i)}\) in the vertex proof converge in \(L^1\) even when \(-1<\beta_i<0\). Write \(V=2r-\Delta_i r^2-|y|^2\) and consider the singular strip \(0<V\le\eta\). If \(\Delta_i\to0\), its integral against \(V^{\beta_i}\) in a bounded window is \(O(\eta^{\beta_i+1})\) uniformly: \(\partial_r V\ge1\) there for small enough \(\Delta_i\), and apply the one-variable change to \(V\) and then Fubini. If \(\Delta_i\) is bounded away from zero, the affine map back to the unit ball has bounded Jacobian factors and converts the strip to a boundary layer of the ball with the same bound, by polar integration. Off the strip the densities converge by ordinary bounded convergence, and the product convergence follows by telescoping in the blocks over a containing product window. These estimates also give uniform bounds for the normalized measure of any fixed window over \(0<\Delta_i\le1\), so the count moments used for truncated stars remain bounded on compact anchor-intensity ranges.

The local finite Poisson convergence, general-position and convex hull arguments are otherwise unchanged. The bad-normal corridor witnesses still have infinite intensity: in a leading paraboloidal block the mass at arbitrarily large \(r_i\) with tangents bounded is comparable to \(\int^\infty r_i^{\beta_i}\,dr_i=\infty\), and likewise in a corridor with one tangent coordinate far out and \(r_i\) sufficiently large relative to its square. A small normalized interior ball around the anchor has a uniform positive lower density for all fixed \(\beta_i>-1\) and all \(0<\Delta_i\le1\). Thus the nonmembership bound \(C e^{-c z}\) from the \(d+1\) interior simplex subballs and the positivity from an empty bounded cap both hold. The \(s_i\)-density prefactors also remain bounded: the only change near zero is the already retained power \(-\delta_i\), with \(\delta_i<1\). In particular the exact vertex proof works on its own throughout this range.

## 2. Dyadic control of every anchored facet moment

This replaces the marked Blaschke–Petkantschin tightness step of the positive-beta all-face note. For each actual facet choose its outward cap, true slopes \(t_i=h/v_i\), and the dyadic label of the order theorem: call its depths \(B_i=2^{-k_i}\), \(k_i\ge0\), and its snapped block normals the angular marks. Thus \(t_i\ge B_i/2\) always and \(t_i\le B_i\) if \(B_i<1\); a zero \(v_i\) is a saturated block. The two deterministic product patches satisfy
\[
 \text{facet tuple}\subset Q_{\rm out},\quad Q_{\rm in}\subset\text{open cap},
 \qquad \mu_\beta(Q_{\rm in})\ge cP,\quad \mu_\beta(Q_{\rm out})\le CP,\quad
 P=\prod_i B_i^{q_i}.
\]
There are at most \(C\prod_i B_i^{-(d_i-1)/2}\) angular labels per depth tuple. Thus the expected number of marked anchor-facets at a label is bounded by \(C(nP)^d e^{-c nP}\), by the deterministic \(d\)-tuple test. This estimate sums over all labels; no disjointness of patches is needed. Passing from facets to incidences adds at most the fixed factor \(d\).

Put \(Q=\sum_i q_i k_i,\ Z=n2^{-Q}\). After the angular count, the bound per depth tuple is
\[
 C n^\delta Z^{\,d-\delta}e^{-cZ}
                  \prod_{i\in J}2^{-(\delta-\delta_i)q_i k_i}.               \tag{2}
\]
At fixed nonleading \(k_J\) the possible leading tuples in a width-one \(Q\)-slab number at most \(C(1+Q)^{\ell-1}\), by pinning all but one coordinate. Shifting the slabs by \(\log_2 n\), the normalized sum after dividing by \(n^\delta(\log n)^{\ell-1}\) is summable in \(Q-\log_2 n\), since the prefactor in \(Z\) decays at both zero and infinity, and the shift contributes at most polynomial growth in the positive direction. This shows tightness of \(Z\) inside \((0,\infty)\) and, by the geometric factors, of all \(k_i\) in \(J\). Each \(k_i\) in \(I\) goes to infinity in this normalized incidence-mass sense: the loss of one freely chosen coordinate reduces the slab bound by one log power when \(\ell\ge2\); when \(\ell=1\), first bound the nonleading \(k_i\), and a bounded leading index forces \(Q\) bounded and gives exponential suppression.

For a marked anchor \(x\) in an outer block patch of depth \(O(B_i)\), the extra restriction \(\Delta_i(x)\le\eta B_i\) reduces its block patch mass to at most
\[
                           C\eta^{\beta_i+1}B_i^{q_i}\qquad(0<\eta<1/4).
\]
In fact the radius is then bounded below by \(3/4\). The angular region has size \(O(B_i^{(d_i-1)/2})\) by the axial deficit condition, and the radial layer has beta mass \(O((\eta B_i)^{\beta_i+1})\); this also covers a saturated block and dimension one. Restrict a single distinguished tuple point and use independence to multiply (2) by this small factor in \(\eta\). Hence normalized incidence mass where some \(\Delta_i/B_i\) is small tends uniformly to zero as \(\eta\downarrow0\). The upper bound \(\Delta_i\le C B_i\) holds throughout the outer patch.

On the remaining labels, \(z_a=(n-1)\prod_i\Delta_i^{q_i}\) stays in a compact interval away from zero, since it is comparable to \(Z\) by the depth ratios. Each nonleading \(s_i=\Delta_i^{q_i}\) is bounded below. There is no need to impose the earlier truncation at \(s_i\) close to one: when bounded below these blocks have uniformly bounded normalized supports. For each leading block \(B_i\) is small, \(\Delta_i/t_i\) is bounded away from zero, and the anchor radial direction makes angle \(O(\sqrt{B_i})\) with the true cap direction (use the actual axial deficit \(\le t_i\)). In the anchor-normalized cap normal, divide all components by \(h\) before taking unit length. Its leading axial components are \((\Delta_i/t_i)(u_i\cdot u_i')\), bounded from zero, and its leading tangent components are bounded by \(C(\sqrt{\Delta_i}/t_i)\sqrt{B_i}\); all nonleading components are bounded since \(t_i\) is bounded from zero. The normalized leading axial components therefore admit a common positive lower bound. We have proved precisely the needed tightness of good anchor-facet incidences, now without a bounded section density.

A face-star omitting such bad facets omits at most \(\binom{d-1}{j}\) anchored \(j\)-faces per omitted facet. The all-face proof now applies unchanged with nonleading \(s_i\) only truncated from below, local point-measure convergence supplied by §1, and its moment error supplied by (2). In the resulting formula (1) the integral is finite by this tightness and facet domination, and strictly positive by the dyadic order theorem and the positive vertex lower bound. Poissonization uses the deterministic polynomial bound on face numbers.

## 3. Exact mass for a second product beta measure

Let the sampling distribution still have exponents \(\beta_i>-1\), and let \(\nu\) be the product with any test exponents \(\beta'_i>-1\) on the same body. In the radial variables \(s_i=\Delta_i^{q_i}\), write its densities \(w_i'(s)\) and coefficients \(A_i'\) by replacing \(c_i,\beta_i\) in \(w_i,A_i\) by the test normalization \(c_i',\beta_i'\), and replacing the exponent \(-\delta_i\) by \(\alpha_i-1\), where \(\alpha_i=(\beta_i'+1)/q_i\). Keep \(q_i\) determined by the **sampling** law. Set \(\alpha=\min_i\alpha_i,\ I'=\{i:\alpha_i=\alpha\},\ J'=[m]\setminus I',\ \ell'=|I'|\). Let \(p_{I'}(z,s_{J'})\) be the same anchored nonmembership probability, now using parabolic sampling blocks on \(I'\) (with their sampling exponents) and the given finite blocks on \(J'\). Then
\[
\boxed{\displaystyle
 \mathbb E\nu(G\setminus P_n)\sim
 \frac{\prod_{i\in I'}A_i'}{(\ell'-1)!}\,
 n^{-\alpha}(\log n)^{\ell'-1}
 \int_{(0,1)^{J'}}\int_0^\infty
 z^{\alpha-1}p_{I'}(z,s_{J'})\,dz
 \prod_{j\in J'}s_j^{-\alpha}w_j'(s_j)\,ds_{J'} .
}\tag{4}
\]
Indeed integrate the independent test anchor and use the exact same log-simplex change as for the vertex law, now on \(I'\). That argument for nonmembership uses only that the specified leading depths tend to zero and the remaining depths stay positive, not the criterion selecting the set. The \(z\)-majorant has the same exponential tail and exponent \(\alpha>0\); the remaining radial factors are integrable since \(\alpha_j>\alpha\). For Lebesgue measure take every \(\beta_i'=0\) and multiply by the product of the ball volumes. Poisson count concentration also gives (4), because the missing test mass is at most one.
