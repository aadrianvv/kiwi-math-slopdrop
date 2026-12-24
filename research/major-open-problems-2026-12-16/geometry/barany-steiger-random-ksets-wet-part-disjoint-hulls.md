# Random $k$-sets and disjoint hulls: all-dimensional exact means and the wet-part law

**Original scope.** [Bárány–Steiger 1994, §3.1, pp. 257–258](https://www.renyi.hu/~barany/cikkek/57.pdf#page=15) distinguish the distribution function of the mass cut off by a random directed hyperplane and its derivative. In higher dimensions they could analyze the derivative under positive smooth curvature, and suggested the fixed-$k$ and proportional-$k$ facet orders for all convex bodies. We establish the derivative comparison and the uniform interpolating facet order, and give exact equivalents in all dimensions when both populations diverge. For true $k$-sets, equivalently disjoint random hulls, [Rogers (1978)](https://doi.org/10.2307/3213434) and [Buchta–Reitzner 1997, §3](https://link.springer.com/content/pdf/10.1007/s004400050114.pdf#page=14) study the plane; the latter obtain the exact proportional-population equivalent there. The deterministic identities of [Andrzejak–Welzl, Remark 5](https://link.springer.com/content/pdf/10.1007/s00454-002-2778-4.pdf#page=8) reduce actual $k$-sets to oriented facets in $d=2,3$, but not in $d\ge4$. Our conic argument handles the true $k$-set count in all dimensions; it does not assert such a deterministic reduction. Clarkson's coordinate-product estimates and [Leroux–Rademacher 2021](https://arxiv.org/abs/2106.04782) concern other bounds and hypotheses. No deterministic worst-case $k$-set bound is claimed.

Let $K\subset\mathbb R^d$, $d\ge2$, be any convex body. The sampling law $\mu$ may be uniform, or have a continuous strictly positive probability density $f$ on $K$ (and zero outside). Let $g(p)$ be the density on $(0,1)$ of the **sum over both orientations** of the mass of the positive side of the hyperplane through $d$ independent points. Its integral is 2. A $k$-facet is an oriented $d$-tuple hyperplane through $d$ sample points with exactly $k$ other sample points on its positive side; a $j$-set is a subset of $j$ sample points cut out strictly by a halfspace. Write $e_k(N)$, $a_j(N)$ for their counts. Write $P_{j,k}$ for the probability that independent samples of sizes $j,k$ from $\mu$ have disjoint hulls. With $j,k\to\infty$ at arbitrary relative rates, $N=j+k$ and $\lambda=j/N$,
\[
 \mathbb E a_j(N)\sim \frac{N^{d-1}}{d!}\,g(\lambda),\qquad
 P_{j,k}\sim \frac{N^d}{d!}\,\mathrm B(j+1,k+1)\,g(\lambda).        \tag{1}
\]
For $k,N-d-k\to\infty$ one also has
\[
  \mathbb E e_k(N)\sim \frac{N^{d-1}}{d!}\,g\!\left(\frac{k}{N-d}\right).      \tag{2}
\]
For uniform sampling let $w_K(p)$ be the fraction of $K$ in the union of caps of mass at most $p$. Then, with constants only of $d$,
\[
 g(p)\asymp_d p^{d-2}w_K(p)\quad(0<p\le\tfrac12),\qquad
 \mathbb E e_k(N)\asymp_d N(k+1)^{d-2}w_K((k+1)/N)
 \quad(0\le k\le (N-d)/2,\ N\ge N_d).                                       \tag{3}
\]
The formulas also give a conditional separating-plane limit in §5.

## 1. Cap quantiles and regularity of the plane density

Use ordinary spherical area $du$ on $\mathbb S^{d-1}$. In direction $u$ let $S_u(p)$ be the hyperplane section cutting off upper mass $p$, and let $a_u(p)=\int_{S_u(p)} f\,d\mathcal H^{d-1}$. The affine hyperplane Blaschke–Petkantschin formula gives
\[
 g(p)=\int_{\mathbb S^{d-1}}g_u(p)\,du,\qquad
 g_u(p)=\frac{(d-1)!}{a_u(p)}
       \int_{S_u(p)^d} \operatorname{vol}_{d-1}[x_1,\ldots,x_d]
                             \prod_{i=1}^d f(x_i)\,dx_i .        \tag{4}
\]
In fact the normal columns in coordinates for $(u,t,x_1,\dots,x_d)$ have determinant of magnitude $(d-1)!\operatorname{vol}_{d-1}[x_i]$. Each unoriented tuple contributes two descriptions, as required by the definition of $g$. Converting signed offset to mass contributes $1/a_u(p)$. All sections for $0<p<1$ are full in their hyperplanes. Their Hausdorff continuity in offset and direction follows from compactness and interpolation on either side of the cutting plane. This gives positivity and continuity of (4), by dominated convergence in local rotated coordinates, and $g(p)=g(1-p)$ by orientation reversal.

We need uniform regularity even as $p$ approaches 0 or 1. Fix a direction, write $W$ for the width and $t$ for depth from the upper supporting plane. Between depths $0<t_1<t_2<W$, interpolation from a supporting point on either side gives
\[
 S(t_1)\supset \text{translate of }(t_1/t_2)S(t_2),\qquad
 S(t_2)\supset \text{translate of }\big((W-t_2)/(W-t_1)\big)S(t_1).   \tag{5}
\]
Let $p=p(t)$. For $p\le1/2$, the distance $W-t$ to the opposite support is uniformly bounded below, since the complementary mass is at least $1/2$ and section densities are bounded above. Interpolating from that support, (5) gives $a(s)\le C a(t)$ for $s<t$ (for continuous positive $f$, use its fixed upper/lower bounds). Therefore $p(t)\le C t a(t)$. With signs reversed, $1-p(t)\le C(W-t)a(t)$ for $p\ge1/2$. Integrate the resulting estimates for $dt/dp=1/a(t)$:
\[
 |\log(t'/t)|+\left|\log\big((W-t')/(W-t)\big)\right|
    \le C\,|\operatorname{logit}(p')-\operatorname{logit}(p)|.     \tag{6}
\]
The estimates are uniform in $u$. After an affine John normalization the constants for uniform $f$ depend only on $d$. In (4) the unweighted numerator scales with degree $(d-1)(d+1)$ under section homotheties and the denominator with degree $d-1$. Thus (5)–(6) bound $g_u(p')/g_u(p)$ by
\[
 C\exp\!\big(C\,|\operatorname{logit}(p')-\operatorname{logit}(p)|\big).
\]
Also the ratio tends to 1 uniformly in $u,p,p'$ as the logit difference tends to zero: the two homothety ratios tend uniformly to one; each map in (5) tends uniformly to the identity on the fixed bounded body, so the positive continuous weights change by relative $o(1)$. For uniform $f$ there is no prefactor $C$ in the exponential estimate. The same regularity holds for $g$.

We will also use almost-monotonicity toward the middle: $g(p')\le Cg(p)$ for $0<p'\le p\le1/2$. In (4) the expected simplex volume of $d$ uniform points in a $(d-1)$-body is comparable, with dimension-only constants, to its volume: affine-normalize the section between a ball and a dimension-only dilation, and for the lower bound place each point in a small fixed neighborhood of a vertex of a fixed interior simplex. The fixed upper/lower density bounds give the same comparison for the section sampling law with $f$. Thus $g_u(p)\asymp |S_u(p)|^d$. For $p'\le p\le1/2$ the second inclusion of (5) embeds a fixed positive dilation of the shallower section into the deeper one, because $W-t$ is bounded below. This gives the claim.

## 2. Oriented facet counts and the 1994 derivative question

Condition on an unordered $d$-tuple of sample points. Its two possible oriented facet events are binomial in the mass $p$:
\[
 \mathbb E e_k(N)=\frac{\binom Nd}{N-d+1}\,
               \mathbb E g(U),\quad U\sim\operatorname{Beta}(k+1,N-d-k+1).
                                                                    \tag{7}
\]
For any integers $j,k\to\infty$, if $U\sim\operatorname{Beta}(j+1,k+1)$, put $X=U/\lambda$, $Y=(1-U)/(1-\lambda)$. Then $X,Y\to1$ in probability. For every fixed pair of real exponents $a,b$, the beta formula and the gamma ratio give $\mathbb E X^aY^b\to1$, including higher powers used for uniform integrability. This holds even when $\lambda\to0$ or 1. By (6), $\mathbb E g(U)\sim g(\lambda)$; the same argument works uniformly for the ratios $g_u(U)/g_u(\lambda)$. This proves (2).

For uniform $f$, (7) at $k=0$ gives $\mathbb E e_0(N)\asymp_d N^{d-1}g(1/N)$. For the upper bound split $\min(U,1-U)$ at $1/N$, using almost-monotonicity below and a fixed polynomial bound from (6) above; the scaled positive beta moments are uniformly bounded. For the lower bound there is a fixed positive beta probability of $\min(U,1-U)\asymp1/N$. Now $e_0(N)$ counts ordinary hull facets, whose mean is comparable to $Nw_K(1/N)$ by [Bárány 1989, Theorem 1](https://www.renyi.hu/~barany/cikkek/34.pdf#page=3). Thus $g(1/N)\asymp_d N^{2-d}w_K(1/N)$. Bracket general small $p$ between $1/(N+1)$ and $1/N$ and use (6) and monotonicity of $w_K$; this gives the first assertion of (3). It extends to $p\le1/2$ by (6), monotonicity, and $w_K(p)\ge p$. This establishes directly the derivative comparison left for nonsmooth bodies by Bárány–Steiger; their older cumulative estimate is not claimed as new.

In (7) put $p_0=(k+1)/N$ for $0\le k\le(N-d)/2$. The same beta upper bound gives $\mathbb E g(U)\le C_dg(p_0)$, using symmetry, almost-monotonicity, and bounded positive moments of $U/p_0$. For a lower bound $\min(U,1-U)\asymp p_0$ with uniform positive probability. One direct check represents $U=A/(A+B)$ with independent gamma variables of shapes $k+1,N-d-k+1$; each gamma variable has probability uniformly bounded below of lying between $1/2$ and 16 times its mean, by Paley–Zygmund and Markov. Applying (6) on that event gives the lower bound. Combining with the first part of (3) proves the stated facet profile, including the fixed and proportional cases and the whole intervening range.

## 3. Separator cones and the leading ray term

Draw all $N$ points from $\mu$ and color a uniformly random $j$-subset positive, the rest negative. For lifted vectors $Z_i=(X_i,1)$ and signs $\sigma_i$, consider the closed cone $Q=\{w:\sigma_i\langle w,Z_i\rangle\ge0\ \forall i\}\subset\mathbb R^{d+1}$. Almost surely every at most $d+1$ lifted vectors is linearly independent. If $Q$ contains a nonzero vector, its slope is nonzero (both colors occur); it has at most $d$ active equalities, and we can make those inequalities strict by a small displacement solving the independent linear constraints. Thus $Q$ is either $\{0\}$ or full dimensional, nontrivial and pointed. The latter is equivalent to disjointness of the hulls by strict separation.

The conic intrinsic-volume face formula and conic Gauss–Bonnet (see [Amelunxen–Lotz, §2 and Corollary 4.4](https://arxiv.org/pdf/1512.06033)) give the indicator $2(v_1(Q)+v_3(Q)+\cdots)$. Every extreme ray comes from $d$ points on its oriented hyperplane and feasibility of the signs at all remaining points (strict almost surely). Its internal angle is $1/2$. For a given active sign pattern $\sigma\in\{+,-\}^d$ with $r$ positives, its external angle $\gamma_\sigma$ is the Gaussian angle of the cone generated by $-\sigma_i Z_i$ in their common $d$-dimensional span. Across all sign patterns these cones partition the span except for their boundaries, because the $Z_i$ form a basis there. Thus $\sum_\sigma\gamma_\sigma=1$ pointwise.

Given a ray of an active tuple, put $p=\mu(\langle w,(x,1)\rangle>0)$. Feasibility off the active set has probability $p^{j-r}(1-p)^{k-d+r}$. Multiply by the probability of that active color pattern, $(j)_r(k)_{d-r}/(N)_d$, and by $\binom Nd$ for choosing the active set. The exact expected ray term is the integral over the two oriented hyperplanes of $d$ independent points of
\[
 \frac1{d!}\sum_{\sigma}\gamma_\sigma
         (j)_r(k)_{d-r}p^{j-r}(1-p)^{k-d+r}.                      \tag{8}
\]
Divide the integrand by $N^d p^j(1-p)^k/d!$. Each of its finitely many scalar factors tends to one on the relative beta window $X,Y\to1$, and is bounded by a fixed monomial in $X^{-1},Y^{-1}$ up to a dimension-only factor. The angles sum to one. The beta estimates and (6) therefore give
\[
 \mathbb E[2v_1(Q)]\sim (N^d/d!)\,\mathrm B(j+1,k+1)\,g(\lambda).  \tag{9}
\]

## 4. The higher odd face terms are negligible even in the sparse side regime

For $0\le \ell\le d-2$ take $\ell$ independent active sample points, then choose $w$ uniformly on the sphere orthogonal to their lifts. Let $g_\ell$ be the density of its cap mass inside $(0,1)$; for $\ell=0$ use the uniform direction in $\mathbb R^{d+1}$ and ignore masses 0 and 1. We claim
\[
 g_\ell(p)\le C[p(1-p)]^{-(d-\ell)}g(p).                          \tag{10}
\]
Here is a double-coarea proof with bounds. For $\ell\ge1$, the equations $\langle w,Z_i\rangle=0$ on $\mathbb S^d$ have Jacobian $J_Z=\sqrt{\det(\langle Z_i,Z_j\rangle)}$ at their common zero. Disintegrate these equations in the other order using $w=(u,-t)/\sqrt{1+t^2}$. Spherical area contributes $(1+t^2)^{-(d+1)/2}\,du\,dt$, and the $\ell$ scalar equations contribute $(1+t^2)^{\ell/2}$ when integrated in the $\ell$ point normal coordinates, leaving $\ell$ variables on the section. The argument can be obtained by averaging normalized indicators of shrinking intervals for the equations. For fixed $Z_i$, their linear map on the projection to their span has determinant $J_Z$; the bounded projection density of $\mathbb S^d$ onto an $\ell$-plane supplies a uniform bound after multiplication by $J_Z$. The density is bounded because $\ell\le d-2$. In the other order, when the approximate equations hold and $K$ is bounded one has $|w'|$ bounded below, where $w'$ is the spatial component of $w$. Thus the normal integrations divided by the strip widths are uniformly bounded. The small-strip limit and Fubini follow by dominated convergence (continuous tests and interior sections suffice). The convention $\ell=0$ uses just the spherical area factor.

On the exact section, subtracting the first lift from the others gives
\[
 J_Z\le C(\ell-1)!\operatorname{vol}_{\ell-1}[x_1,\ldots,x_\ell].
\]
The remaining offset weight is at most 1; changing $t$ to $p$ contributes $1/a_u(p)$. Hence the density contribution for each $u$ is bounded by $C a_u(p)^{\ell-1}$ times the expected $(\ell-1)$-simplex volume of $\ell$ points sampled from the normalized section density (take zero-dimensional volume 1). For $\ell=0$ it is bounded by $C/a_u(p)$.

Let $r_S$ be the inradius of the section. Uniformly in direction, $r_S\ge c\min(t,W-t)$ by interpolating an inscribed interior ball section toward either support. The argument in §1 then gives $a_u(p)r_S\ge c\min(p,1-p)$. Moreover, adjoining one further random point in a section enlarges the expected simplex volume by at least $c r_S$ until full section dimension is reached. To see this, project to one unit direction perpendicular to the current affine span. The projection of a uniform law has density at most $(d-1)/\operatorname{width}(S)$ in that direction, by concavity of the $(d-2)$-section volume to power $1/(d-2)$ (in section dimension one it is the ordinary interval density). This bound follows by joining a maximal cross section to each endpoint and integrating. The actual density is comparable to the uniform one, and the width is at least $2r_S$. Thus a point is at least $c r_S$ from the affine span with probability bounded below; use the base-times-height formula. Consequently for $\ell\ge1$ the ratio of its density contribution to $g_u(p)$ is at most $C(a_u(p)r_S)^{-(d-\ell)}$. For $\ell=0$, the denominator $g_u(p)\ge c a_u(p)^{d-1}r_S^{d-1}$ yields the same bound because the section radius is uniformly bounded. Integrating over $u$ gives (10).

A face of dimension $d+1-\ell\ge3$ has exactly $\ell$ active constraints, by general position. Dropping its external-angle factor and integrating the internal-angle test over the orthogonal sphere, we bound its expected contribution by sums, over $r=0,\ldots,\ell$, of
\[
 C\,(j)_r(k)_{\ell-r}\int_0^1 p^{j-r}(1-p)^{k-\ell+r}g_\ell(p)\,dp .
\]
This includes the interior when $\ell=0$. Insert (10). The beta moment estimates with fixed exponents, along with (6), show this is at most
\[
 C N^\ell[\lambda(1-\lambda)]^{-(d-\ell)}
                  \mathrm B(j+1,k+1)\,g(\lambda).
\]
After division by (9) the factor is $O((N\lambda(1-\lambda))^{-(d-\ell)})=o(1)$ as both sample sizes diverge. There are finitely many higher odd face dimensions, proving (1) for the disjoint-hull probability. Exchangeability gives $\mathbb E a_j(N)=\binom Nj P_{j,N-j}$ and $\binom Nj\mathrm B(j+1,N-j+1)=(N+1)^{-1}$, proving the true-set equivalent.

## 5. Conditional separating plane and planar check

On separation one may select a boundary separating ray with probabilities equal to its external angles, and use any measurable ray on the leftover probability: the weights sum to $2v_1(Q)\le1$. By §4 that leftover probability conditional on separation tends to zero. The same calculation as (8)–(9), now with measurable tests in $(u,p)$, shows that the selected direction and cut mass have joint law at total-variation distance $o(1)$ from the product of $g_u(\lambda)\,du/g(\lambda)$ and $\operatorname{Beta}(j+1,k+1)$. Indeed the uniform logit-ratio convergence of $g_u$ and the finite scalar factor bounds give the corresponding normalized integrand error in $L^1$, uniformly over such tests. Its mass is asymptotically Gaussian when centered at $\lambda$ and divided by $\sqrt{\lambda(1-\lambda)/N}$, by the independent gamma representation of beta and the delta method (both gamma shapes diverge, regardless of relative rate). At an interior limiting proportion this gives a fixed directional limit independent of that Gaussian. The selected ray may be weakly separating, with exactly $d$ sample points on its plane, as is natural for a boundary witness.

For uniform $K$ of area one in $d=2$, if $L(u,p)$ denotes chord length at the cut, the expected length of the segment between two uniform chord points is $L/3$. Thus (4) gives $g(p)=\tfrac13\int_{\mathbb S^1}L(u,p)^2du$, which is $8/3$ times Buchta–Reitzner's section functional in §3. Stirling in (1) gives their constant $4\sqrt{2\pi}/3$ when the powers $\lambda^{j+1/2}(1-\lambda)^{k+1/2}$ are kept outside the limit. In $d=3$, the deterministic low-dimensional identity already turns (2) into the true-set equivalent (1). The conic argument is needed here for arbitrary dimension and the conditional ray law.
