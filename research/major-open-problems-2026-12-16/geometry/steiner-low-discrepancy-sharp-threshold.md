# The low-discrepancy Steiner problem, with a sharp planar logarithmic threshold

Research draft, 17 December 2026. This answers Bianchi–Burchard–Gronchi–Volčič (2012), Open Problem 5.2. It concerns literal convergence to the centered ball, not just convergence after rotating.

## 1. Statement

For unit directions $u_1,u_2,\ldots$ in $S^{d-1}$, d≥2, write $\sigma$ for the probability surface measure and define the prefix cap discrepancy
$$
 D(N)=\sup_{\text{spherical caps }C}
 \left|\frac{\#\{i\le N:u_i\in C\}}N-\sigma(C)\right|,\qquad
 F_j=1+\max_{2^j\le N\le 2^{j+1}} N D(N).
$$
If
$$ \sum_{j\ge1}\frac{2^j}{F_j^2}=\infty,\tag{1} $$
then for every compact nonempty $K\subset\mathbb R^d$ the successive Steiner symmetrals $K_n=S_{u_n}\cdots S_{u_1}K$ converge both in Hausdorff distance and in symmetric difference to the centered closed ball $K^*$ equimeasurable with K (the singleton at zero for a null-volume K). The compact-set Steiner convention is used: a nonempty zero-length fibre becomes a singleton on the symmetry hyperplane. In the plane the caps are arcs, so this includes all sequences of minimal discrepancy, indeed every sequence with $D(N)=O(\sqrt{\log N/N})$.

The logarithmic threshold is sharp as a uniform planar assertion. For every c>1/2 there is an equidistributed sequence with
$$ D(N)=O((\log N)^c/\sqrt N) $$
along which even a translated disk of positive radius fails to converge. In fact its band discrepancies $F_j$ have order $2^{j/2}j^c$. No characterization of sequences that fail (1) is asserted.

## 2. Parallel sets and a quadratic displacement estimate

Use $K^\delta=K+B_\delta$, the closed δ-parallel set. The iterates remain in a fixed centered ball $B_R$, by monotonicity and $S_u B_R=B_R$. Steiner preserves volume and is nonexpansive in symmetric difference, by comparing the centered intervals on each fibre. Also
$$ (S_uK)^\delta\subset S_u(K^\delta). \tag{2}$$
For completeness, the sum of two nonempty parallel fibres at respective base points is contained in the fibre at the summed base point of their Minkowski sum; its length is at least the sum of the two lengths by the one-dimensional Brunn–Minkowski inequality (also valid if one nonempty set has measure zero). Thus the corresponding centered intervals' sum is contained in the centered interval after symmetrizing the Minkowski sum. Use the ball as the second set to obtain (2). These are also [Bianchi et al. (2012), (2.1)–(2.2)](https://arxiv.org/pdf/1206.2041#page=3).

For a fibre E of length l and the centered interval I of length l define $a=|E\setminus I|=|I\setminus E|$. Its second-moment drop is bounded below by the cheapest way to exchange a mass a across the two endpoints of I. Namely remove thickness a/2 just *inside* each endpoint and add thickness a/2 just *outside* each endpoint. Writing $r=l/2$ gives
$$ \int_E t^2\,dt-\int_I t^2\,dt
 \ge 2\int_0^{a/2}\bigl((r+s)^2-(r-s)^2\bigr)\,ds
 =\frac12 l a^2 .\tag{3}$$
The ordering of $t^2$ as a function of $|t|$ proves this minimizing comparison separately on the inside and the outside, and 0≤a≤l makes the strips admissible. A slice of zero measure contributes neither side.

The key is that for **parallel** sets, the reciprocal fibre length is integrable with a bound uniform in the unsmoothed compact set and the direction. Fix δ>0, let $A=K^\delta$, and let $P$ be the projection of K on $u^\perp$. For $y\in P^\delta$ of distance $s<\delta$ from P, a ball of radius δ centered at a point of K over a nearest projected point contributes a chord of length $2\sqrt{\delta^2-s^2}$ to the fibre of A. Write $m=d-1$ and $V_P(t)=|P+B_t|_m$. For all $0<r\le t$ we have
$$V_P(t)\le (t/r)^m V_P(r). \tag{4}$$
For finite P, intersect each Voronoi cell with the t-ball of its own site. Radial contraction about the site in its convex Voronoi cell gives an injective map onto a subset of its r-ball intersection, with volume factor $(r/t)^m$. Sum over disjoint cell interiors (their boundaries are null). For compact P, take finite ε-nets $P_\epsilon\subset P$ and use $P^t\subset P_\epsilon^{t+\epsilon}$ and $P_\epsilon^r\subset P^r$, then let ε decrease to zero. Thus uniformly for $0<h\le \delta/2$,
$$ |\{y:\delta-h<\operatorname{dist}(y,P)\le\delta\}|_m
 \le V_P(\delta)-V_P(\delta-h)\le C_{d,R,\delta}h. \tag{5}$$
Consequently the distance δ level is null, and summing dyadic layers near it yields $\int_{P^\delta} l(y)^{-1}\,dy\le C_{d,R,\delta}$: on $s\le\delta/2$ the length is bounded below, while on the layer $\delta-s$ between $2^{-i-1}\delta$ and $2^{-i}\delta$ we have $l^{-1}\le C_\delta 2^{i/2}$ and layer volume at most $C_{d,R,\delta}2^{-i}$. This proof does not assume convexity or regularity of K.

Let $\mathcal E(A)=|A|+\int_A |x|^2\,dx$. By Fubini, (3) and Cauchy–Schwarz with the preceding fibre bound,
$$
 |A\triangle S_uA|=2\int a(y)\,dy
 \le C_{d,R,\delta}\bigl(\mathcal E(A)-\mathcal E(S_u A)\bigr)^{1/2}.
 \tag{6}
$$
The perpendicular squared term cancels fibrewise since the lengths agree. Now take $A=K_n^\delta$, $A'=K_{n+1}^\delta$ and $u=u_{n+1}$. By (2), $A'\subset S_u A$, so
$$e=\mathcal E(A)-\mathcal E(A')\ge0,\quad
 |S_uA\setminus A'|\le e,\quad
 |A\triangle S_u A|+|A\triangle A'|\le C_{d,R,\delta}\sqrt e.\tag{7}$$
The last inequality follows by the triangle inequality and (6), absorbing $e$ in a fixed multiple of $\sqrt e$ since all the sets lie in $B_{R+\delta}$. This explains why the natural summability exponent is two. Without the parallel-set fibre estimate a direct cubic moment bound would give a weaker discrepancy threshold.

## 3. Rich windows with negligible displacement

Fix $\delta_l=2^{-l}$ for l≥1 and define the bounded nonincreasing quantity
$$ E_n=\sum_{l\ge1}2^{-l}\mathcal E(K_n^{\delta_l}). $$
Each individual summand is nonincreasing by (7). Put $N_j=2^j$ and $e_j=E_{N_j}-E_{2N_j}$, so $\sum e_j<\infty$.

For an integer r≥1, cover the sphere by finitely many open caps of spherical radius $1/(3r)$ about a $1/(4r)$-net. Choose a constant $B_r\ge1$ so large that a block of $\ell_j=\lceil B_r F_j\rceil$ consecutive directions with indices in $[N_j+1,2N_j]$ contains at least one member of each cap. This follows from the difference of prefixes: the count in cap C is at least $\ell_j\sigma(C)-2F_j$, and all prescribed caps have positive spherical measure. Such a block therefore gives a $1/r$-net of directions on $S^{d-1}$.

For fixed r discard bands with $\ell_j>N_j/2$. Their weights $N_j/F_j^2$ are summable, since for all large such bands $F_j\ge N_j/(4 B_r)$, so (1) still diverges on the remaining bands. In those bands we can partition into at least $N_j/(2\ell_j)$ disjoint full blocks (discarding a final shorter block). One block has total E-drop at most $2e_j\ell_j/N_j$. Since the band weights diverge and the e_j sum converges, for each r we can find arbitrarily late eligible bands with $e_j F_j^2/N_j<r^{-2}B_r^{-2}$. Choose one later than all previous choices. The resulting r-rich blocks, from iteration k_r to $k_r+\ell_{j(r)}$, have
$$ \ell_{j(r)}\bigl(E_{k_r}-E_{k_r+\ell_{j(r)}}\bigr)\longrightarrow0,\tag{8}$$
because $\ell_j\le2 B_r F_j$. For each **fixed** l, total drop in the unweighted energy of its δ_l-parallel sets across such a block is bounded by $2^l$ times the aggregate drop. Summing (7) by Cauchy–Schwarz, their total symmetric-difference variation in the block is at most
$$ C_{d,R,\delta_l}\left[2^l\ell_{j(r)}(E_{k_r}-E_{k_r+\ell_{j(r)}})\right]^{1/2}\to0.$$
The deviation from exact symmetrization in its chosen direction, at any step of the same block, also tends to zero by the first term of (7). The choice of late bands is simultaneous for all fixed l through the single aggregate energy; no uniform bound in l is required.

## 4. Compact limit and the whole sequence

By compactness in the Hausdorff metric inside $B_R$, pass to a subsequence with $K_{k_r}\to L$ nonempty compact. For each fixed l, their δ_l-parallel sets converge in symmetric difference to $L^{\delta_l}$, as in [Bianchi et al., Lemma 3.1(i)](https://arxiv.org/pdf/1206.2041#page=5). Directly, Hausdorff closeness by ε gives the inner and outer sandwiches $L^{\delta_l-\epsilon}\subset K_{k_r}^{\delta_l}\subset L^{\delta_l+\epsilon}$, and (4) in dimension d (or (5) and continuity from above) makes the shells vanish in volume. By (8) and (7), the same L¹ convergence holds uniformly over every offset set within the chosen blocks.

Fix any unit u and choose a step in each selected block with its direction tending to u (richness). Nonexpansiveness in the set variable and continuity of symmetrization under changing directions now yield
$$ |L^{\delta_l}\triangle S_u(L^{\delta_l})|=0$$
for every l. For direction continuity, write each new symmetrization by conjugation with an orthogonal map tending to the identity and carrying u to the new direction; rotations are continuous on bounded measurable indicators in L¹, and fixed-direction symmetrization is nonexpansive. Thus there is no use of Hausdorff continuity of $S_u$ on rough sets.

To identify $L^{\delta_l}$, first note that it is the closure of its interior, because a point at distance exactly δ_l from L can be approached along its segment to a nearest point of L. Its rotations/reflections have the same property. Equality almost everywhere with each reflection therefore gives exact reflection invariance: otherwise a point separated from the other closed set has a neighborhood meeting the first interior in positive volume. The orthogonal group is generated by the reflections, so $L^{\delta_l}$ is radial. Steiner invariance in one direction additionally makes almost every parallel fibre an interval centered on the hyperplane, up to null sets. A radial set with this property agrees almost everywhere with a centered ball: for transverse radii q in a full-measure set, change variables $r=\sqrt{q^2+t^2}$ on $t>0$ to see that the radial indicator on $(q,\infty)$ is an initial interval up to a null set. Taking such q↓0 proves the radial assertion. Since the offset set and positive-radius ball are closures of their interiors, they agree exactly. As l→∞, $L=\bigcap_l L^{\delta_l}$ is itself a centered ball, possibly a point.

For volume, $|L|\ge|K|$ follows by Hausdorff outer inclusion of $K_{k_r}$ into arbitrarily small parallel sets of L and preservation of |K|. Conversely $|L^{\delta_l}|\le |K^{\delta_l}|$ by the offset L¹ limit and monotonicity of offset volumes from (2). Let l→∞ to obtain equality $|L|=|K|$. The maximal radius of $K_n$ is nonincreasing by containment in centered balls. The ball subsequence therefore forces it to converge to the radius of L. As |K_n|=|L| and $K_n$ is contained in centered balls of radii approaching that radius, the full sequence converges in symmetric difference to L. Hausdorff convergence follows as well: exterior distances are bounded by the excess radius, while any fixed-size open ball about a point of L missed by $K_n$ along a subsequence would give a positive uniform deficit in $|K_n\cap L|$ (if the radius is positive); compactness of L gives the uniform deficit. If its radius is zero, the outer radius already settles both conclusions.

## 5. Sharp logarithmic threshold and the older power example

If $D(N)=O(N^{-1/2}(\log N)^c)$ with c≤1/2, then $F_j=O(2^{j/2}j^c)$ (enlarging constants for small j), and (1) follows from the divergent $\sum j^{-2c}$.

For c>1/2, choose small κ>0 and $\alpha_n=\kappa/(\sqrt{n+1}\,(\log(n+2))^c)\in(0,\pi/2)$, put $\beta_n=\sum_{i\le n}\alpha_i$ and $u_n=(\cos\beta_n,\sin\beta_n)$. We have $\sum\alpha_n=\infty$, $\sum\alpha_n^2<\infty$, and angles tend to change by zero each step. As in the projection mechanism of [Bianchi et al., Example 2.1](https://arxiv.org/pdf/1206.2041#page=4), take a disk initially centered at a nonzero point on the line perpendicular to the direction at angle zero. A Steiner step projects the center onto the new perpendicular line and keeps the radius. Thus its centers rotate with angles $\beta_n$ and their norms decrease to a strictly positive limit because $\prod_n\cos\alpha_n>0$. Since $\beta_n\to\infty$ with increments going to zero, there are subsequences with distinct limiting centers. This gives nonconvergence even for positive-area disks.

Here is a uniform discrepancy calculation, including the proper comparison to the older power example. Linearly interpolate $\beta(t)$ between integers. For an arc I let $f_I=1_I-\sigma(I)$ viewed as a periodic function of the angle, with a primitive bounded by $2\pi$. In the continuous angle integral on $[0,\beta_N]$ the time density is the piecewise constant nondecreasing reciprocal angular speed $1/\alpha_{\lceil t\rceil}$ (as a function of angle). Stieltjes integration by parts against that monotone weight bounds the centered integral by $O(1/\alpha_N)$, uniformly in I. The difference between the continuous time integral on [0,N] and the sum of the n=1,…,N samples is at most a constant times $1+\beta_N$, since only unit intervals crossing an arc endpoint can contribute and each periodic endpoint is crossed once per turn. Thus
$$ N D(N)\le C(1/\alpha_N+1+\beta_N). \tag{9}$$
For the chosen α this gives the claimed upper and equidistribution. For a lower band bound, take $L=\lfloor b/\alpha_N\rfloor$ with fixed small b>0 and N large, so $L=o(N)$ and the L angles after N all stay in one arc of length fixed b. The difference of the two prefix discrepancies on that arc is at least $(1-\sigma(I))L$. Consequently one of $N D(N)$ and $(N+L)D(N+L)$ is $\Omega(L)$, giving the matching dyadic lower bound on $F_j$ (choose N=$2^j$). The same argument and (9) for $\alpha_n\asymp n^{-\sigma}$, $1/2<\sigma<1$, give band order $2^{j\sigma}$ and the pointwise upper $D(N)=O(N^{\sigma-1})$. In particular the $N^{-\sigma}$ discrepancy printed for this power example just before Open Problem 5.2 cannot hold: the prefix-difference lower bound contradicts it. The corrected exponent reconciles their genuine counterexamples with the sufficient condition here.

## 6. Exact prior scope

[Bianchi–Burchard–Gronchi–Volčič (2012), Open Problem 5.2](https://arxiv.org/pdf/1206.2041#page=9) asks for all minimally discrepant circle sequences and every compact initial set. Their Theorem 5.1 treats Kronecker directions, Example 2.1 the rotating nonrounding mechanism, and Lemma 3.1 the offset limit; these are credited and used above. [Asad–Burchard (2020)](https://arxiv.org/abs/2005.13597) treats the van der Corput sequence via its self-similarity and still leaves the general low-discrepancy question. The current argument uses no arithmetic structure of a low-discrepancy sequence, gives the general summability gate in every dimension, and yields the sharp planar logarithmic threshold. It does not address arbitrary equidistributed sequences without a quantitative hypothesis, nor Open Problems 6.2–6.3. A focused primary-source search did not identify a later exact solution of 5.2.
