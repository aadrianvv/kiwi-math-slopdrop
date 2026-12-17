# Joint logarithmic expansions, including intrinsic losses and Hausdorff distance

Let $K$ be a fixed full-dimensional polytope in $\mathbb R^d$, $d\ge3$. Use the boundary-sampling models and density hypotheses of [the intrinsic-volume companion](random-polytope-wall-kubota.md): the density is bounded and bounded below, with continuous extensions on the individual walls. In particular it may jump between walls. For $n$ fixed observations, or a Poisson sample of mean $n$, form their hull $Q_n$. Let
$$
B_n=(\mathbf f(Q_n),n\Delta V_{d-1}),\qquad
Z_n=\left((n^{1/(d-k)}\Delta V_k)_{1\le k\le d-2},\
 n^{d/(d-1)}\Delta V_d,\
 (n^{1/(d-1)}\operatorname{dist}(v,Q_n))_{v\in\operatorname{vert}K},\
 n^{1/(d-1)}d_H(K,Q_n)\right),
$$
where $\Delta V_i=V_i(K)-V_i(Q_n)$. On an empty hull use the conventions of the earlier companions. Repeated coordinates, including the maximum of the vertex distances, are allowed.

**Theorem.** Every joint cumulant of a fixed nonempty list of coordinates of $(B_n,Z_n)$ that contains a coordinate of $Z_n$ is bounded as $n\to\infty$ in both models. Suppose additionally that the density on each wall is polynomial on the cells of a finite polytopal subdivision. Then every joint cumulant of $(B_n,Z_n)$ equals
$$
P(\log n)+O(n^{-\eta}) \qquad(\eta>0),
$$
with the same polynomial $P$ in the two models. Its degree is at most $d-2$, and it is **constant if the list contains a coordinate of $Z_n$**. Every fixed joint raw moment, and in fact each cumulant, admits asymptotic expansions to arbitrary algebraic precision in rational powers of $n$ times polynomials in $\log n$. The zero-power polynomials of the raw moments agree between the models. The negative-power terms need not agree.

In particular the unnormalized covariance between a face count and a scaled lower intrinsic loss or a scaled Hausdorff distance has a finite limiting constant for the polynomial densities. This does not claim that such constants vanish: independence of the *Gaussian-scaled* block from the local limits does not itself control these unnormalized covariances. The case of ordinary volume and the pure logarithmic block was covered by [the preceding cumulant companion](random-polytope-wall-log.md); here the new issue is the quantitative control of all the distinct lower-volume and metric localization scales.

## 1. Quantitative local proxies

Write $F$ for a face of dimension $k-1$, $\varepsilon=n^{-1/(d-k)}$, and $U_{k,R}$ for the union, over all such faces, of the boundary tubes $\{\operatorname{dist}(x,\operatorname{aff}F)\le R\varepsilon\}$. Use $U_{1,R}$ also for ordinary volume and the vertex distances. There exists $\kappa_0>0$ depending only on the dimension such that for every coordinate $Z$ of $Z_n$ one can construct a proxy $Z_R$ measurable on its corresponding $U_{k,R}$ with
$$
\|Z-Z_R\|_q\le C_q R^{-\alpha_q},\qquad
\|Z\|_q+\|Z_R\|_q\le C_q,\qquad 1\le R\le n^{\kappa_0}
\tag{1}
$$
for every fixed finite $q\ge1$. Constants may depend on $K$, density, and $q$. All bounds hold uniformly in both sampling models; we only use a fixed finite union of these tubes.

For the vertex distances, use the bounded-radius success test and output zero on failure from [the Hausdorff companion](random-polytope-wall-hausdorff.md), §2. Its polynomial failure bound and uniform higher moments give (1) by Hölder. The maximum uses the same bounds and is Lipschitz in the vector. For ordinary volume, use $Y_{n,R}$ from §6 of [the flag theorem](random-polytope-wall-fluctuations.md). Its bound (22) and the polynomial counting of labels at fixed $h,T$ give an exponentially decaying tail in $\max_i|t_i-L/(d-1)|$ for the sum there: either $h$ or $|T-L|$ is at least a constant times that threshold, up to a fixed additive error. Take the threshold $\log(R/C)$; if $R\le n^{\kappa_0}$ with $\kappa_0<1/(d-1)$, all retained labels are positive for sufficiently large $n$. As in that argument, the corresponding normalized caps have generator values in $[1/R,R]$ (enlarge the fixed $C$), so are already counted in $Y_{n,R}$. Local geometry is conical and the vertex windows disjoint in this range. The exponentially decaying log-label tail proves (1).

For the lower intrinsic volumes, let $r=d-k\ge2$ and use the definitions $h,\delta_n,B_i,D_i,b(E,F),m_y$ of the intrinsic-volume companion, §§1–3. Choose, for example,
$$
\beta=\tfrac14,\quad \zeta=\tfrac{1}{100d},\quad
\delta=R^{-\zeta},\quad \kappa_0=\tfrac1{10d}.
$$
Adjust constants for bounded $R$. Restrict the integration in (A) of that companion to the following good parameters: $b(E,F)\ge\delta$, the smallest singular value of $\pi_{E_0}:S_F\to E_0$ is at least $\delta$ (omit when $k=1$), and all barycentric coordinates of $y$ in its fixed face simplex are at least $\delta$ (omit for a point).

For visible $F$, $E\cap S_F^\perp$ is almost surely a line; it is uniform in projective $S_F^\perp$ by orthogonal invariance of $E$. Each fixed extreme ray of $C_F$ has scalar product in absolute value at most $\delta$ against its unit direction with probability $O(\delta)$, by the sphere belt bound in dimension $r+1\ge3$. Thus the $b$ cutoff discards at most $O(\delta)$ in Haar measure. For the singular-value cutoff, generate $E$ by $k$ independent uniform vectors in the ambient unit ball. An almost-kernel unit vector of $S_F$ has scalar products $O(\delta)$ with all $k$ vectors, and so does a point of a $C\delta$-net on the unit sphere of $S_F$ of size $O(\delta^{-(k-1)})$ (the coarser ambient bound suffices). Each scalar product with a fixed unit vector has bounded density, so the union bound is $O(\delta)$. The singular values on $S_F$ of the projections to $E$ and to $E_0$ are the same since $S_F\perp\nu$. The integral of $m_y^{-1/r}$ over the discarded $y$ set is $O(\delta^{1-1/r})$: use the region where the omitted barycentric coordinate is largest, bound it below by $1/k$, and integrate the remaining coordinate powers over the simplex, or a containing cube. Formula (F) of the intrinsic-volume companion now bounds the discarded contribution in each fixed $L^q$ by a negative power of $R$.

At a good pair $(E,y)$ choose the bracketing relative neighborhoods in the simplex as in §3 of that companion. They may be chosen so their arbitrary representatives enclose a ball centered at $y$ of radius $c\delta$ in $S_F$, and each has measure at least $c m_y\ge c\delta^{k-1}$. Their projected representatives enclose a ball at $w=\pi_{E_0}y$ of radius $c\delta^2$. Thicken in a wall containing $F$, as in that proof, with thickness $c\varepsilon R^\beta$. Each thickening has expected count at least $c\delta^{k-1}R^{\beta r}$. In the actual dual program the $B_i$ differ from the projections of the unthickened representatives by at most $C\varepsilon R^\beta$, so the smaller bracketing ball persists uniformly for $R\le n^{\kappa_0}$ and large $R$. Thus, except on probability $C\exp(-c R^{\beta r-\zeta(k-1)})$, there are anchors with heights $D_i\le C R^\beta$ whose perturbed projections bracket $w$ with the stated margin. This includes the point case with no slope.

On the bracketing event, every feasible affine competitor in the finite program with value at $w$ nonnegative has value at $w$ at most $C R^\beta$ and slope at most $C R^\beta\delta^{-2}$, by evaluation on the bracketing ball. This applies to the program using only the radius-$R$ tube, since the anchors lie there for large $R$. All $B_i$ from the entire body stay uniformly bounded. Every point outside the tube has $D_i\ge\delta R$, greater than the upper bound on the candidate affine value there, since $\beta+3\zeta<1$. Such points therefore cannot change the program. This verifies equality of the local and full primal optima by ordinary finite-dimensional linear-programming duality, not only convergence of the local program.

At good $(E,y)$ use the exact sample-coordinate program for the tube and clip its nonnegative optimum at $R$, using $R$ if infeasible; set the proxy integrand zero at the bad parameter pairs. Insert this optimum in (A), interpreting $\delta_n$ in that integrand as $\varepsilon$ times the optimum divided by $h$. This lies below one for $R\le n^{\kappa_0}$ and large $n$. The measurable proxy agrees with the full integrand on the bracketing and global interior-ball events, since $C R^\beta<R$. On their complement the proxy integrand is $O(R)$, and (F) plus the bracketing failure bound and Hölder control the discrepancy by any negative power of $R$ after integration. The global failure is exponentially small, and all factors are at most polynomial in $n$ there; for the full expression this follows also from the deterministic bounded body. This proves (1).

## 2. Intersections between a tube and a logarithmic patch

Use the frame, patch $P_A(t)$, quantities $m,a,T,y$, and domain $\mathcal T$ of the flag theorem, §2. For each tube scale $k$ define
$$
r=d-k,\quad \tau=L/r,\quad t_k^*=(0^{k-1},\tau^{r+1})\in\mathbb R^d .
$$
There are constants such that
$$
 n\mu(P_A(t)\cap U_{k,R})
 \le C R^d \sqrt y\,
     \exp[-c\|t-t_k^*\|_\infty+C a].
\tag{2}
$$
This holds even when the tube face is not incident to the wall in question. Work in a common wall of the integration. In the proof of (8)–(9) of the flag theorem its equation eliminates a coordinate $t_j$, so the ordered surviving labels $s_i$ for $1\le i\le d-1$ bound a rectangular box of coordinate widths $C e^{-s_i}$. The projection onto the wall of $\operatorname{aff}F$ has dimension at most $k-1$. Enlarge it to that dimension if necessary; a tube inside this wall implies $r$ independent affine constraints of tolerance $C R e^{-\tau}$ in the surviving coordinates. Choose a nonsingular $r$-column minor of their coefficient matrix. For all other coordinates fixed, each of these $r$ coordinates is within $C R e^{-\tau}$ of one center. Integrate with the box constraints. The result is at most
$$
 C\prod_{i\le k-1}e^{-s_i}\prod_{i>k-1}\min(e^{-s_i},R e^{-\tau});
$$
indeed this is the worst product over the choices of the $r$ constrained coordinates, since their length ratios are largest for the shortest sides. All matrices here come from finitely many faces, walls and frames. With $s^*=(0^{k-1},\tau^r)$ this gives
$$
 n\mu(P_A(t)\cap U_{k,R}\cap H)
 \le C R^r\sqrt{n e^{-\sum_i s_i}}\ e^{-\|s-s^*\|_1/2}
$$
for each wall $H$. Here $\sum_i s_i=T+m-t_j$, as in (9). The maximum surviving label is within $C(1+a+(m-t_j)_+)$ of the inserted label $t_j$ after comparison to $m$; reinstating $t_j$ is thus at that cost from inserting another copy of the largest surviving label. The near ordering of $\mathcal T$ also means the sorted full list lies within $C(1+a)$ of $t$ in sup norm. Since $m-t_j$ is bounded below by a fixed constant, the factor $e^{-(m-t_j)/2}$ and the displayed distance exponent together yield (2), after decreasing $c$. Sum over the finitely many faces and walls.

## 3. Bounded mixed cumulants and fixed-size comparison

The integrated logarithmic scores of the flag and surface companions represent $B_n$ in the Poisson model, with any differences having exponentially small $L^q$ norms and with deterministic additions irrelevant to cumulants of order at least two. For a fixed finite order, (6) of the flag theorem also applies to the surface coordinate after inserting an extra factor of a fixed power of $y$, which can be absorbed in its exponential moment envelope. Denote a resulting envelope for a sufficiently high $L^q$ norm of the score at label $t^j$ by
$$
G_j=y_j^\epsilon e^{-c_0(y_j+a_j)},\qquad \int_{\mathcal T}G_j\,dt^j=O(M)
$$
by (7), with constants adjusted as necessary.

Take $s\ge1$ cell scores and at least one local statistic. Replace all local statistics by their proxies at a common radius $R$, using their union of tubes. Put
$$
D=\max_{j\le s}\min_k\|t^j-t_k^*\|_\infty,
$$
where the minimum ranges over the finitely many tube scales in the list. When $D$ is bounded use Hölder directly. Otherwise join two cell nodes if their labels are within $D/(2s)$, and join a cell to a single local node if it is within $D/(2s)$ of any center. The farthest cell from the centers is not connected to the local node, by the triangle inequality along a path with at most $s$ edges. Thus one can split all cell and local variables into two nonempty groups, with all local variables in one group, so cross label distances and cross distances to every center for the other group are at least $D/(2s)$.

As in (10) of the flag theorem, replace the common part of the two groups' Poisson observation regions by an independent copy for one group, producing independence and hence zero cumulant. Probability of any hit in the common region of the two independent configurations is at most twice its intensity or one, whichever is smaller. Cell-to-cell intensity is bounded by (8) of the flag theorem and cell-to-local intensity by (2). Apply the usual cumulant moment-partition identity and telescope the affected moment terms, using a sufficiently small power of this probability in Hölder. By (1) the local proxy moments are uniformly bounded, including after this distribution-preserving resampling. Absorb the positive multiples of $a_j$ and powers of $y_j$ into the moment envelopes, reducing the probability exponent first if necessary. Choose
$$
R=\min(n^{\kappa_0},e^{\epsilon' D})
$$
with $\epsilon'>0$ sufficiently small that $R^d$ in (2) still leaves exponential decay in $D$. This bounds the proxy cumulant by $C e^{-cD}\prod_jG_j$. The replacement of the actual local variables by their proxies costs at most $C R^{-\alpha}\prod_jG_j$ by (1), Hölder and the same finite moment identity.

The integral of $e^{-cD}\prod_jG_j$ is bounded: the envelopes are bounded, and $e^{-cD}\le\prod_j\exp[-(c/s)\min_k\|t^j-t_k^*\|_\infty]$, whose integrals on $\mathbb R^d$ are uniformly bounded under translation of each of the finitely many centers. The remaining error from $R^{-\alpha}\le e^{-\alpha\epsilon'D}+n^{-\alpha\kappa_0}$ tends to zero after integration of its second term, by (7). This proves the claimed $O(1)$ Poisson cumulants; the pure local moments are uniformly bounded by (1). All Fubini uses follow, at fixed order and $n$, already from the integrable moment envelopes.

For clarity a power-saving comparison for each fixed joint raw moment between the sampling models is available independently. Use $R=n^\kappa$ in (1), with $0<\kappa<\kappa_0$ small, at a cost $O(n^{-c}M^s)$ from replacing local variables, where $s$ is the number of integrated scores in the moment. For deterministic labels and these deterministic tubes, use the union of all their observation regions, with mass $p$ satisfying
$$
np\le C\big(\textstyle\sum_j y_j+R^{d-1}\big).
$$
For the tube contribution use orthogonal coordinates on each bounded wall or (2) before intersecting with any box; a tube at scale $k$ has mass $O((R\varepsilon)^{d-k})$. The restrictions of the binomial and Poisson samples to the union can be coupled to agree except with probability at most $\min(1,Cnp^2)$, by the elementary binomial-to-Poisson total variation bound on their counts, and identical iid locations given equal counts. Telescope moment products (or test their equality when the processes coincide), and apply Hölder using (1) for proxies and the score envelopes in both models. A small power of $np^2$ costs $n^{-c'}(1+\sum_j y_j)^C$ for some $c'>0$ when $2\kappa(d-1)<1$, and the extra polynomial is absorbed in the envelopes. Integrating gives $O(n^{-c''}M^s)$, also if $s=0$. Exponentially rare model errors and deterministic terms do not matter. Passing from moments to cumulants involves a finite polynomial in moments that grow at most polylogarithmically. The two cumulants therefore differ by a negative power of $n$, and the fixed-size bounds follow.

## 4. A semialgebraic finite-anchor formula for all moments

Assume now the piecewise polynomial density. We extend (6) of the logarithmic companion, retaining its treatment of face counts, surface area and volume. For every fixed raw moment the new coordinates too admit a finite-anchor representation, up to exponentially small error, by bounded semialgebraic domain and weight $g$, and a semialgebraic excluded mass $w$:
$$
 n^{\gamma+p}\int_{\mathcal D}g(z)e^{-n w(z)}\,dz
 \quad\text{or}\quad
 n^{\gamma}(n)_p\int_{\mathcal D}g(z)(1-w(z))^{n-p}\,dz.
\tag{3}
$$
All sums below are of bounded length at fixed moment order except for the choice of the finitely many anchor labels from the sample, whose factorial integrations produce (3). Gaussian perturbations in fan counts can be replaced by uniform ball directions, as in the logarithmic companion.

**Projected volumes.** Use Cauchy–Kubota for $V_k(Q_n)$. Each integration over $E$ is represented by $k$ auxiliary independent uniform vectors in the ambient unit ball, taking their span $E$ (the law is Haar by rotational invariance). Almost every $E$ has projection of rank $k$ on every wall, so projected observations have a density in $E$. Thus projected facets are simplices almost surely, by conditioning on the sample count and Fubini. On the good event that $Q_n$ contains a fixed ball about zero, the projected volume is the sum of volumes of the pyramids from zero over these facets. Each oriented projected facet is certified by $k$ anchor points and an empty open cap in $E$; the cap lifts to a half-space test on the original boundary. Plane, orientation and pyramid weights are semialgebraic; the projection matrix itself is $G(G^TG)^{-1}G^T$ for the auxiliary column matrix $G$, and the pyramid volume is a Gram determinant square root divided by $k!$. Degenerate tests are discarded, and the good event fails exponentially. Both true and auxiliary statistics there have at most polynomial size in $n$ and the sample count. Expand powers of the deficits using deterministic $V_k(K)$ and these projected-volume integrals.

**Distances.** Fix a vertex $v$ and translate it to zero. On the full-dimensional good event the nearest point $z_*$ to the hull has positive distance, almost surely: if $v$ belonged to the hull of sampled points in $K$, extremality forces $v$ among those points. Its nearest supporting plane $z_*\cdot x=\|z_*\|^2$ cannot coincide with an old wall plane. If such a wall contains $v$, it would have zero distance; otherwise $v$ is strictly on the occupied side of that wall of $K$, so the half-space opposite $v$ has no full-dimensional subset of $K$ in it. The supporting plane of $Q_n$ would require precisely that opposite half-space to contain $Q_n$. This is a contradiction.

A minimal support for $z_*$ consists of $1\le k\le d$ affinely independent contact points, with $z_*$ in the relative interior of their simplex. The plane is determined from those anchors by projecting zero onto their affine span. It has almost surely no extra contacts: conditional on the anchors, a hyperplane not coincident with an old wall has probability zero for each other continuous wall observation. Discard tests whose plane equals an old wall; then on the good event exactly one unordered tuple passes affine-independence, relative-interior, positive-distance and open-cap-vacancy tests. Conversely any such tuple gives the nearest point, by the elementary convex projection characterization. All these conditions and its output distance are semialgebraic. To handle the maximum (Hausdorff distance), include tuple tests simultaneously for all vertices and take the maximum of their reconstructed distances. Distance to a convex body is convex, hence its maximum over $K$ is attained at a vertex. There are finitely many vertices of the fixed body. Simultaneous tests can share anchors, which are handled by overlap patterns. The exceptional event has exponential probability and the auxiliary sums have at most polynomial growth in the count and $n$.

In every term the listed anchors themselves are checked against the open cap constraints. All other points must avoid the union of the relevant caps; a pure wall test applies only to its own wall. The probability mass $w$ is semialgebraic by clipping polytopal density cells and using inclusion-exclusion and polynomial simplex integrals, exactly as in the preceding log companion. All auxiliary variables have bounded domains with constant Lebesgue densities. Boundedness of $g$ follows from truncating invalid configurations and the deterministic volume and distance bounds on $K$ (the normalizing $n^\gamma$ is already factored out). This proves (3).

## 5. Expansion and cancellation

Apply verbatim the one-variable integration argument of §3 of the logarithmic companion to (3). In the binomial formula first discard $w>1/2$ at exponentially small cost and use $-\log(1-w)$ as phase. The cumulative signed pushforward for either phase is constructible by [Cluckers–Miller, Theorem 1.3](https://arxiv.org/abs/0911.4373). One-variable Puiseux preparation, followed by termwise integration against $e^{-nt}$, gives the asserted rational power-log expansions to arbitrary algebraic precision. The argument includes atoms at phase zero by integrating the cumulative pushforward rather than assuming a phase density. The factorial factors in (3) are polynomials in $n$ of fixed degree. Cumulant expansions follow from the moment-partition identity. The growth bounds of §3 and the pure logarithmic cumulant bound rule out all positive powers of $n$, and imply the stated degree bounds at $n^0$. The negative-power model error from §3 proves that both models have the same polynomial at $n^0$ for every fixed joint moment and cumulant. This completes the proof.
