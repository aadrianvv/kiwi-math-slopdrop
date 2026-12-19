# Facet fluctuations of block-beta polytopes with one strictly leading block

[Besau–Gusakova–Thäle, Open Problem 5.6 (2024), printed pp. 34–35](https://arxiv.org/pdf/2411.19163#page=35) asks for facet-number variance asymptotics, a CLT, and a rate of convergence in their block-beta model. We prove all three when one block has strictly largest adjusted dimension, in any number of factors and for the full integrable range of beta parameters. In particular this covers the uniform product of two balls of unequal dimensions, not just a cylinder. Tied adjusted dimensions, including the uniform product of equal-dimensional balls singled out in the original problem, are not treated. The [exact mean constants](../geometry/besau-gusakova-thale-all-beta-exact-faces-and-weighted-loss.md) and [asymmetric interval-mark cylinder fluctuation theorem](besau-gusakova-thale-beta-cylinder-facet-variance-rate.md) are separate results; neither supplies the covariance estimate below. Single-ball variance asymptotics in the uniform case already occur in [Calka–Schreiber–Yukich, Theorem 8.1](https://arxiv.org/abs/0912.4339).

Let \(K=\prod_{i=1}^{k} B^{d_i}\) have product probability \(\mu\) with block densities proportional to \((1-|x_i|^2)^{\beta_i}\), \(\beta_i>-1\). Write
\[
 a_i=1+\beta_i,\qquad r_i=(d_i-1)/2,\qquad q_i=r_i+a_i,\qquad
 \alpha_i=r_i/q_i.
\]
Assume \(k\ge2,\ \alpha:=\alpha_1>\max_{i>1}\alpha_i\), and put \(d=\sum d_i,\ m=d_1-1,\ \epsilon=n^{-1/(2q_1)}\); thus \(\alpha>0\) and \(\epsilon^{-m}=n^\alpha\). For the hull of \(n\) independent samples or of a Poisson sample of mean \(n\), let \(H_n\) count its facets (zero for a deficient-dimensional hull). In both models, with the same \(v\in(0,\infty)\) and some \(\eta>0\),
\[
 \operatorname{Var}H_n\sim v n^\alpha,\qquad
 \sup_t\left|\Pr\!\left[\frac{H_n-\mathbb EH_n}
                                  {\sqrt{\operatorname{Var}H_n}}\le t\right]
                     -\Phi(t)\right|=O(n^{-\eta}).                      \tag{1}
\]
The covariance formula for \(v\) is in §3. The variance proof and strict positivity do not use the quantitative normal approximation.

## 1. Actual cap heights give local random variables at every scale

At a facet, write its oriented open outer cap as \(\sum_i v_i D_i(u_i,x_i)<h\), where \(v_i\ge0\), \(u_i\in\mathbb S^{d_i-1}\), \(D_i(u,x)=1-u\cdot x\), and \(h>0\) is the deficit from the supporting value of the whole product. Set \(t_i=h/v_i\), with \(t_i=\infty\) if \(v_i=0\). Almost surely all samples are interior and in general position; complete their oriented \(d\)-tuple tests by the same definition even when the full sample has exactly \(d\) points. These tests give the facet count at full dimension, and the difference on deficient dimension is exponentially negligible in every fixed moment for mean-\(n\) Poisson input. There is almost surely no \(d\)-tuple with a normal vanishing in the first block, by absolute continuity; zero weights in the label definition can in any case be assigned a fixed direction.

Use the dyadic patches from the [all-beta mean bound](../geometry/besau-gusakova-thale-negative-beta-all-faces-and-missing-volume.md). Here are all their properties used in the variance argument. With \(b_i=2^{-j_i}\), \(j_i\ge0\), require \(b_i/2<t_i\le b_i\) for \(t_i\le1\), and take \(b_i=1\) for \(t_i>1\). Replace each \(u_i\) by a nearest point of a fixed separated net at radius \(c_0\sqrt{b_i}\), with \(c_0=(64k)^{-1/2}\), breaking ties deterministically. For \(d_i=1\) use the two-point sphere. At a fixed depth vector \(b\) there are at most \(N_b\le C\prod_i b_i^{-r_i}\) product net labels. If \(u_i'\) is the snapped direction, define an inner patch \(I=\prod_i\{D_i(u_i',x_i)\le c_0^2 b_i\}\), and an outer patch \(U=\prod_i U_i\), where \(U_i=\{D_i(u_i',x_i)\le2 b_i\}\) when \(b_i<1\), and is the whole block otherwise. Every cap of the label contains \(I\) strictly and its cap **and section** are contained in \(U\). Indeed, perturbing the direction by \(\zeta\) changes the deficit upward by at most \(|\zeta|\sqrt{2D_i}+|\zeta|^2/2\), from \(|u_i-x_i|^2\le2D_i\); apply this estimate in both directions. The inner deficits sum to \(<h\) since \(t_i>b_i/2\). The ball cap mass is between \(c t^{q_i}\) and \(C t^{q_i}\) for \(0<t\le1\), by marginal integration (the one-dimensional marginal is proportional to \((1-s^2)^{q_i-1}\)). Consequently for \(P=\prod_i b_i^{q_i}\) one has \(\mu(I)\ge cP,\ \mu(U)\le CP\). For each fixed \(b\), an outer patch meets at most \(C\) other outer patches of that depth vector: in each nonsaturated block an intersection entails snapped directions within \(4\sqrt{b_i}\) (both within \(2\sqrt{b_i}\) of one point), and ordinary net packing applies. Saturated blocks have only a bounded number of directions.

For any deterministic restriction on the geometry of the oriented tuple, count the facets satisfying it separately at each label. The resulting score \(Y\) is a function **only** of the sample in \(U\): enumerate \(d\)-tuples, test their cap label and the restriction, and test emptiness against only points in \(U\). This exact local computation, unlike replacing the score by a patch count, is essential. For a contributing tuple every vertex lies outside \(I\), and no other point can lie in \(I\). A product of two such tuple indicators uses \(s\) distinct vertices with \(d\le s\le2d\). Factorial moments in the Poisson model, or choosing the \(s\) indices and excluding \(I\) for the other \(n-s\) points in the fixed-count model, yield
\[
 \mathbb EY^2\le C\sum_{s=d}^{2d}(nP)^s e^{-c nP}
          \le C(nP)^d(1+nP)^d e^{-c nP}.                            \tag{2}
\]
Constants allow two orientations and all overlap patterns. The estimates are uniform for all restrictions and \(n\ge4d\).

In fixed-count sampling, for any disjoint deterministic patches of probabilities \(p_1,p_2\), the absolute covariance of functions of the two patch lists is at most their standard-deviation product times
\[
                         \sqrt{\frac{p_1p_2}{(1-p_1)(1-p_2)}}.      \tag{3}
\]
For a single point the restrictions are a location if present and a null symbol otherwise. Given their mutually exclusive membership indicators, nonconstant within-patch locations have zero cross-pairing, so only the two conditional means enter. The indicators have the absolute correlation in (3). For independent observations expand centered list functions in the orthogonal coordinate-subset decomposition (mean zero in each participating coordinate). Different subsets have zero cross-pairing, and on a common subset the conditional expectation is the tensor product of the one-coordinate operators. Its norm is at most (3) to the power of the subset size, bounded by (3). Cauchy–Schwarz over subsets proves the assertion. Lists without labels are functions of the indexed lists. Degenerate probabilities can be omitted or handled by the trivial unit bound.

For fixed \(b\), let \(Y_b\) sum its scores over directions. Overlapping pairs cost \(C N_b\) copies of the bound (2); other pairs are independent for Poisson input, and cost an extra factor \(CP\) for fixed-count sampling by (3) when \(P\) is small. Since \(N_bP\le C\prod_i b_i^{a_i}\le C\), their total cost is no larger. When \(P\) is bounded away from zero there are only \(O(1)\) labels and the trivial covariance bound suffices. Thus in either model
\[
             \operatorname{Var}Y_b
                 \le C N_b (nP)^d(1+nP)^d e^{-c nP}.               \tag{4}
\]

## 2. A power-small centered tail from the strict gap

Write \(z=nP\) and \(\sigma_J=\sum_{i>1}q_i j_i\). From (4),
\[
 n^{-\alpha/2}\sqrt{\operatorname{Var}Y_b}
 \le C\,2^{-\frac12\sum_{i>1}(\alpha-\alpha_i)q_i j_i}\,
           z^{(d-\alpha)/2}(1+z)^{d/2} e^{-cz/2}.                 \tag{5}
\]
For fixed nonleading indices the \(z\)'s decrease geometrically in \(j_1\). The sum of the \(z\) factor is uniformly bounded, and its sum over \(z>T\ge1\) is \(O(e^{-c'T})\), uniformly in the initial \(z\). The first factor in (5) is geometrically summable in the other indices. Minkowski on centered variables therefore gives an \(O(n^{\alpha/2})\) standard deviation for the full count.

Let \(H_{n,L}\) retain precisely the facets with \(t_1\le L\epsilon^2\). There are fixed \(\theta,C>0\) for which
\[
 \left\|(H_n-H_{n,L})-\mathbb E(H_n-H_{n,L})\right\|_2
                      \le C n^{\alpha/2} L^{-\theta}
                   \quad(1\le L\le \epsilon^{-2}).                 \tag{6}
\]
For omitted facets \(b_1\ge L\epsilon^2\), including the saturated case. Hence \(z\ge L^{q_1} 2^{-\sigma_J}\). Either \(z>L^{q_1/2}\), controlled by the preceding exponential tail, or \(\sigma_J\ge(q_1/2)\log_2 L\). In the latter range use half the geometric weight in (5) to obtain the power of \(L\) and sum the other half. Formula (4) applies with the additional deterministic restriction \(t_1>L\epsilon^2\) inside each label, so no regularity of a cutoff boundary is needed here. Countable sums cause no issue: all partial nonnegative counts are bounded by twice the \(d\)-th power of the sample count, and there are only finitely many actual facets. The deficient-dimensional convention contributes an exponentially small error, which is absorbed in (6).

## 3. Fixed-cutoff covariance limit and a strictly positive constant

Denote the mark product by \(M=\prod_{i>1} B^{d_i}\) and its law by \(\nu\). At leading-sphere anchor \(u\) use \(x_1=(1-\epsilon^2 H)u+\epsilon s,\ s\in u^\perp\simeq\mathbb R^m\), and keep \(z=(x_i)_{i>1}\) as marks. On bounded windows the rescaled Poisson input converges in intensity \(L^1\) to \(\Pi\) with intensity
\[
 c_{\beta_1,d_1}(2H-|s|^2)^{\beta_1}{\bf1}_{2H>|s|^2}
                      \,ds\,dH\,d\nu(z).                           \tag{7}
\]
Indeed \(n\epsilon^{m+2+2\beta_1}=1\), and the finite-\(n\) factor is the positive part power of \(2H-\epsilon^2H^2-|s|^2\). For \(\beta_1<0\), change the height variable to this level function in a boundary slab: its derivative in \(H\) is bounded below, and the mass of levels \(0<w<\delta\) is \(O(\delta^{1+\beta_1})\) uniformly. On the complement ordinary dominated convergence applies. Marks are an unchanged probability factor, even if they have unbounded densities. Fixed-count windows converge also: the count in each fixed rescaled union window is binomial of mass \(O(1/n)\), tends to its Poisson law, and conditional locations have converging density. Both models have moments of every fixed order bounded on every such window.

In \(\Pi\) a candidate lower facet is a \(d\)-tuple on its affine height plane
\[
                       H=A+B\cdot s+\sum_{i>1} C_i\cdot x_i
\]
with no point strictly below that plane. Put \(\Delta=A+|B|^2/2+\sum_{i>1}|C_i|\). Let \(\xi_L(w)\) count such facets with \(B\in B_{\mathbb R^m}(w,1)\) and \(\Delta\le L\). Their caps and vertices lie in a bounded window: inside the paraboloid domain one must have \(|s-B|^2/2\le\Delta\), and for such \(s\) the plane height is bounded above by \(\Delta-|B|^2/2+B\cdot s\). Thus each count is finite. Under the parabolic translation \((s,H)\mapsto(s+v,H+v\cdot s+|v|^2/2)\), \(B\) translates by \(v\) and \(\Delta\) is unchanged; (7) is invariant. The field is stationary and its covariance has bounded support for fixed \(L\).

For the finite input let \(X_{n,L}(u)\) count the retained facets whose leading exterior unit normal \(u_1\) lies within angular distance \(\epsilon\) of \(u\). Every relevant cap and section is contained in the deterministic window
\[
             W_{n,L}(u)=\{D_1(u,x_1)\le C L\epsilon^2\}\times M,    \tag{8}
\]
by the same direction perturbation estimate as before. It follows that \(X_{n,L}(u)\) is computed exactly from this window, with point-count moments bounded for fixed \(L\). The actual plane above has leading normal proportional to \(u+\epsilon B\), so any counted candidate is a lower facet in these coordinates. Conversely for such a lower plane the exact depth ratio is
\[
 \frac{t_1}{\epsilon^2}
  =\frac{\,A+\sum_{i>1}|C_i|+
                  (\sqrt{1+\epsilon^2|B|^2}-1)/\epsilon^2\,}
          {\sqrt{1+\epsilon^2|B|^2}}\ \longrightarrow\ \Delta .    \tag{9}
\]
In particular at tangent-offset anchors tending to \(w\) on the rescaled sphere the angular test tends to \(B\in B(w,1)\).

Couple the samples on fixed windows using (7). Facet and cutoff tests are continuous at almost every limiting configuration: projected \(d\)-tuples in dimension \(d-1\) are affinely independent, no additional point is on their plane, and the tests \(|B-w|=1\) and \(\Delta=L\) are null. For the latter statements, conditional on projected tuple positions, the map from its \(d\) heights to \((A,B,(C_i))\) is an invertible linear map; the first equality is null in \(B\), and the second is null in \(A\) at fixed slopes. A common bounded window can contain every relevant cap and tuple in the finite and limiting tests for any finite list of fixed offsets, by (8) and the limiting paraboloid bound. Thus the local covariances converge, also with their moments by the uniform higher moment bounds.

Each retained facet contributes exactly the area \(s_\epsilon=|B_{\mathbb S^m}(u,\epsilon)|\) to \(\int X_{n,L}(u)\,dS(u)\). Rotational invariance in the leading block and \(s_\epsilon\sim\kappa_m\epsilon^m\) yield
\[
 \lim_{n\to\infty} n^{-\alpha}\operatorname{Var}H_{n,L}
       =v_L:=\frac{\omega_m}{\kappa_m^2}
               \int_{\mathbb R^m}\operatorname{Cov}(\xi_L(0),\xi_L(w))\,dw,
             \qquad v=\lim_{L\to\infty}v_L,                        \tag{10}
\]
where \(\omega_m=|\mathbb S^m|\) and \(\kappa_m=|B^m|\). Indeed for Poisson input the windows are disjoint beyond angular distance \(C_L\epsilon\), hence the integrand is zero there. For fixed-count input the disjoint-window covariance is \(O_L(1/n)\) by (3), since each \(W\) has probability \(O_L(1/n)\). Its integrated, normalized effect is \(O_L(n^{\alpha-1})=o(1)\). Inside angular range \(C_L\epsilon\) use the tangent area Jacobian and the bounded moments. Reverse triangle inequality for the centered \(L^2\) norms and (6) make the square roots of \(v_L\) Cauchy and transfer (10) to the full counts. No absolute integrability of an uncut covariance field is claimed.

**Strict positivity.** In disjoint instances of the scaled chart with anchors packed along the leading sphere, construct a deterministic shell of \(d\) small blobs. Their projections in \((s,z)\) form a robust simplex surrounding a small central pocket at a fixed interior mark, and all their heights are close to a common \(H_0\) larger than the pocket height \(H_1\); all blobs are strictly above the paraboloid. Require one point in each shell blob and no other points in the clearance window outside the pocket. Each event has uniformly positive probability by (7). The clearance window is a fixed, sufficiently large leading chart with all marks, contained in a leading cap patch allowing order \(\epsilon^{-m}\) disjoint copies.

Here is the effect of this toggle independently of the exterior. With the pocket empty, the shell's plane cuts a cap lying in the clearance window, so the shell is a facet. For any exterior configuration and one pocket point \(y\), any old facet visible from \(y\) has a normal with negative height coefficient: average the inequalities between shell points and \(y\) with positive weights giving zero projected difference, using their strictly higher heights. Write that plane as a lower height bound. Its value at the projection of \(y\) is between the height of \(y\) and the largest shell height; the shell projections surround \(y\) by a uniformly positive margin, and comparison with all shell heights bounds every slope. Its entire cap and section are therefore inside the clearance window, by the quadratic lower bound \(H\ge |s|^2/2\) in the actual chart and boundedness of the marks. There are exactly \(d\) shell points in that window before insertion, so the shell is the sole visible old facet. In a full-dimensional simplicial hull, inserting \(y\) removes this facet, cones every one of its \(d\) ridges to \(y\), and leaves every other facet unchanged. All new planes have uniformly bounded coefficients too: the projected ridge plus the pocket gives a uniformly nondegenerate projected simplex, by strict interiority of the pocket projection. Equivalently comparison in the limiting configuration makes this uniform under small perturbations. By (9), all changed facets are counted for every \(L\ge L_0\) with \(L_0\) fixed. Thus \(H_{n,L}\) increases by exactly \(d-1\).

In the Poisson model condition on the exterior, the shell and clearance conditions, and whether each pocket has at most one point. Fully reveal any unsuccessful window. In the successful ones presence variables are conditionally independent Bernoulli with parameters bounded away from zero and one; mixed configurations preserve each local effect, since all other windows lie outside its clearance. Require a full-dimensional hull from an interior region away from the boundary windows, an exterior event of probability tending to one. The conditional variance lower bound is \(c\) times the expected number of successful windows, at least \(c'\epsilon^{-m}\). Thus \(v_L\ge c'>0\) for all \(L\ge L_0\), proving \(v>0\) in both models. This argument uses full hull facets, not an auxiliary local triangulation count.

## 4. A quantitative normal approximation

Take \(L=n^\tau\) for a sufficiently small fixed \(\tau>0\). Partition the leading sphere by Voronoi cells of a separated net of mesh comparable to \(\epsilon\), and assign the retained facets to the cell containing their leading normal. There are \(O(n^\alpha)\) cells. Each cell score is an exact function of a window of the form (8) at its center (enlarge the fixed constant), of mean count \(O(L^{q_1})\). Clip the score to zero when its window count exceeds a sufficiently large multiple of \(L^{q_1}\). In either model a Chernoff bound and the union bound show that clipping changes nothing with probability \(1-O(n^{-A})\) for every fixed \(A\). Since the original scores are bounded by a fixed power of the total sample count, clipping changes the summed score negligibly in \(L^2\). The clipped scores are bounded by \(O(L^{dq_1})\); their Poisson dependency degree is \(O(L^{r_1})\) by net packing, as overlapping windows must have centers within \(C\sqrt L\,\epsilon\).

By (6) and (10) their summed true standard deviation is asymptotic to \(\sqrt v\,n^{\alpha/2}\). The [Rinott dependency-graph bound, Theorem 2.2](https://doi.org/10.1016/0377-0427(94)90016-7), with \(M_0\) scores bounded by \(B_0\), dependency degree \(D_0\) (increased by one), and standard deviation \(\sigma\), has orders \(D_0 B_0/\sigma,\sqrt{M_0}D_0^{3/2}B_0^2/\sigma^2,M_0D_0^2B_0^3/\sigma^3\). All go to zero by powers for \(\tau\) small, the largest required exponent being \(-\alpha/2+\tau(2r_1+3d q_1)\). Restore the Poisson centered tail using (6). In detail an \(L^2\)-small normalized centered perturbation of squared norm \(e\) changes a normal approximation by at most \(O(e^{1/3})\) plus the original Kolmogorov error, by Chebyshev and the bounded normal density. The ratio of true standard deviations is also within a power of one by reverse triangle inequality, and changing a normal's scale near one costs at most a constant times that ratio error.

Finally couple fixed count and mean-\(n\) Poisson by a common iid sequence and an independent Poisson \(N\) of mean \(n\). An extra point can change clipped cell scores only if it lies in the leading radial shell of thickness \(CL\epsilon^2\), of probability \(p=O(L^{a_1}n^{-(1-\alpha)})\), and then it affects at most \(O(L^{r_1})\) cells, each by \(O(L^{dq_1})\). Conditional on \(N\), the \(|N-n|\) unmatched observations are iid, which gives expected squared shell count \(O(\sqrt n\,p+n p^2)\). Dividing the raw squared difference of the sums by \(n^\alpha\) consequently bounds it by
\[
 C L^{\,2r_1+2d q_1}
                \big(n^{-1/2}L^{a_1}+n^{-(1-\alpha)}L^{2a_1}\big).
\]
Choose \(\tau\) sufficiently small to make both terms decrease by powers as well. Smooth as before, center at the respective true means, and restore the fixed-count centered tail by its own bound (6). This proves the rate in (1). The proof uses the strict gap in (5), which is precisely what fails in the tied case.
