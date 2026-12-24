# The symmetric random hull: exact crosspolytope maximality at high moments

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r278.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

## 1. Statement

Fix $d\ge2$ and $N\ge d$. For an origin-symmetric convex body $K\subset\mathbb R^d$, let $X_1,\ldots,X_N$ be independent uniform points of $K$. Write
$$
 V_{K,N}=\frac{|\operatorname{conv}\{\pm X_1,\ldots,\pm X_N\}|}{|K|},\qquad
 M_{p,N}(K)=\mathbb E V_{K,N}^p,\qquad C=B_1^d=\{x:\|x\|_1\le1\}.
$$

**Theorem.** For every fixed $d,N$ as above there is a finite $p_0(d,N)$ such that for every real $p\ge p_0(d,N)$ and every origin-symmetric convex body $K$,
$$
 M_{p,N}(K)\le M_{p,N}(C),
$$
with equality precisely for linear images of $C$ under invertible maps. Moreover
$$
 M_{p,N}(C)\sim (N)_d(d!)^d p^{-d^2},\qquad (N)_k=N!/(N-k)! .
$$

This concerns the $V$ branch in [Meckes, *Volumes of symmetric random polytopes*, p. 2](https://arxiv.org/pdf/math/0305410v1#page=2), and strengthens the proposed proximity to a crosspolytope at large moments for $N=d$ on [p. 5](https://arxiv.org/pdf/math/0305410v1#page=5) to exact optimality. It gives no small-moment assertion. In the plane the inequality is known for all $p\ge1$ by [Meckes, Theorem 2.9](https://arxiv.org/pdf/math/0305411v1#page=4). The ordinary hull $U_{K,N}$ in a symmetric container is a different problem and has a different high-moment behavior.

The issue is uniformity over varying competitors. In particular, at a crosspolytope, perturbations that are affine on each sign facet separately have zero formal first variation. Facet tilts can disagree at a ridge. We show that the required correction near the ridges has a second-order cost controlled by the energy on the discrete sign cube. After a linear normalization this cost strictly exceeds the quadratic gain of the tilts.

Write $\lambda=dx/|C|$ on $\mathbb R^d$; its restriction to $C$ is a probability. Let $\tau$ be the probability law on $\partial C$ given by $\theta=\sigma\odot x$ (coordinatewise multiplication), where $\sigma\in\{-1,1\}^d$ is uniform and $x$ is independently uniform on the probability simplex $F=\{x_i\ge0,\sum x_i=1\}$. Then
$$
 d\lambda(r\theta)=d\,r^{d-1}dr\,d\tau(\theta).
$$
Write $W(y_1,\ldots,y_N)=|\operatorname{conv}\{\pm y_i\}|/|C|$ and
$$
 Z=Z_{p,N}=\int_{C^N} W^p\,d\lambda^N=M_{p,N}(C).
$$
For $N=d$, $W=|\det(y_1,\ldots,y_d)|$.

## 2. Localization near full volume

We use the finite-strip argument of [*A sharp upper tail and global high-moment simplex maximality*](../r206-sylvester-volume-moments/HIGH-MOMENTS.md), §2, giving the symmetric version here. Suppose $K_j\to T$ in Hausdorff distance, with all bodies symmetric and $T$ full dimensional. Suppose $t_j\downarrow0$ and consider the events $V_{K_j,N}>1-t_j$. If these are possible infinitely often, $T$ is a polytope with some $q\le N$ opposite vertex pairs. The probabilities are $O(t_j^{dq})$. If $q=d$, their contributions from hulls that are not crosspolytopes are $o(t_j^{d^2})$.

Indeed every successful hull converges to $T$: any subsequential limit is contained in $T$ with equal volume. Convergence of generating points along subsequences gives the polytope assertion. For each feasible index choose one deterministic successful reference hull $Q$ and write $P$ for another successful hull. Choose disjoint small neighborhoods of all vertices, opposite neighborhoods paired. At one representative $v$ per pair choose $d$ incident facets of $T$ with independent normals.

For each such facet take a compact positive-area disk in its relative interior close to $v$, on which a functional exposing $v$ is strictly above its maximum on $T$ outside the chosen neighborhood. Over this disk in the outward normal direction the upper roofs of $P$ and $Q$ converge uniformly to the facet plane. Indeed small fixed inward translates of the disk lie in the interior eventually, and outward heights are bounded by Hausdorff convergence. Thus the roof difference has absolute integral at most $|P\triangle Q|\le2t_j|K_j|$. Among the boundedly many affine pieces of each roof there is a pair with a common region of area bounded below by a fixed positive constant. The corresponding plane coefficients differ by $O(t_j)$: the absolute integral of an affine function on any region of that area in the disk dominates a constant times its coefficient norm, by compactness and nullity of the zero set of a nonzero affine function. The eligible reference planes converge to the chosen facet plane by the same argument. The facet of $P$ in this pair must contain a signed sample in the neighborhood of $v$, by the exposing-functional margin. Thus one signed sample there lies in a strip of width $O(t_j)$ about one of a bounded number of deterministic planes.

There are boundedly many assignments of these $dq$ constraints to sample indices, signs and reference planes. Each sample can serve only one representative vertex and sign since the paired neighborhoods are disjoint. A sample with $k$ assigned strips has allowed volume $O(t_j^k)$, by uniform independence of the $k$ limiting normals. This proves the probability bound. For $q=d$, use these $k$ affine strip equations divided by $t_j$ as coordinates, appending $d-k$ fixed complementary linear coordinates so the unscaled limiting system is invertible. On the resulting fixed bounded boxes the joint density is $O(t_j^{d^2})$. Along subsequences of assignments the limiting point locations exist for each fixed coordinate tuple. Almost everywhere only fully constrained samples can tend to vertices, since a sample with free coordinates has injective limiting dependence on them. A limiting hull equal to $T$ requires all vertex pairs, hence $d$ fully constrained samples. All others then have no constraints and, when in $K_j$ along a subsequence, limit to the interior of $T$ almost everywhere. They are eventually interior to the crosspolytope generated by the $d$ samples. Bounded convergence yields the little-$o$ assertion.

By layer cake with weight $p(1-t)^{p-1}dt$, these conclusions give a moment bound $O(p^{-dq})$ and the corresponding $o(p^{-d^2})$ for noncrosspolytope hulls in the second case, along every convergent sequence with $p\to\infty$. Indeed the probability bounds hold jointly for sufficiently small $t$ and large indices by the sequential statement; for fixed larger $t$ the weight is exponentially small. If $T$ is not a polytope with at most $N$ vertex pairs, the entire moment is exponentially small.

In general position the contribution from crosspolytope hulls is exactly
$$
 \binom Nd M_{p+N-d,d}(K). \tag{1}
$$
Choose the $d$ indices of the generating pairs. The other samples must lie inside their symmetric hull, contributing its relative volume to the power $N-d$. Almost surely there are no ties.

## 3. Corner estimates and first reduction

For $N=d$ in $C$, the only matrices with $W=1$ are signed permutations by Hadamard's inequality. Near such a configuration order and flip the columns to be near $e_i$ and write
$$
 y_i=(1-r_i)e_i+z_i,\qquad z_i\perp e_i,\qquad \|z_i\|_1\le r_i .
$$
Then
$$
 |\det(y_1,\ldots,y_d)|=1-\sum_i r_i+O_d\big((\sum_i r_i)^2\big).
$$
On scaling $r_i,z_i$ by $p$, the $p$-th power converges to the product of $e^{-s_i}$ for the scaled deficits $s_i=p r_i$, dominated by $e^{-c\sum s_i}$ on sufficiently small corner neighborhoods. Away from these neighborhoods it is exponentially small. Each column integral at one specified signed vertex has leading factor
$$
 \frac{p^{-d}}{|C|}\int_0^\infty e^{-s}\frac{(2s)^{d-1}}{(d-1)!}\,ds
 =\frac{d!}{2}p^{-d}.
 \tag{2}
$$
Multiplying by $2^d d!$ for the assignments, then using §2 and (1), proves the asymptotic for $Z$.

Suppose the theorem fails along a sequence $p\to\infty$ and noncrosspolytopes $K$ with $M_{p,N}(K)\ge Z$. Normalize linearly and pass to a full-dimensional Hausdorff limit by John's theorem. By §2 the limit must be a crosspolytope and (1) gives
$$
 \liminf\frac{M_{P,d}(K)}{M_{P,d}(C)}\ge1,\qquad P=p+N-d. \tag{3}
$$
Choose a largest-volume origin-centered inscribed crosspolytope of $K$, which exists by compactness, and map it linearly to $C$. Then $K\supset C$, each $|y_i|\le1$ for $y\in K$ by replacing a single basis vector in the determinant, and
$$
 |K|=(1+a)|C|,\qquad a\to0,\qquad K\subset(1+2^d a)C.
 \tag{4}
$$
For the volume convergence, in the original convergent normalization the limit crosspolytope shrunk by factors tending to one lies in the bodies. The last inclusion follows by adding one pyramid over any facet of $C$; the cone from zero over that facet has volume $|C|/2^d$.

We first have $Pa=O(1)$. Use the signed corner coordinates above. Off fixed small neighborhoods the determinant is still bounded away from one by compactness. In a corner, $r_i\ge0$ and $\|z_i\|_1\le r_i+2^d a$, hence the determinant is at most $1-c\sum r_i+C_d a^2$ by the same expansion. Integrating the bound on its $P$-th power and including the normalization gives
$$
 \frac{M_{P,d}(K)}{M_{P,d}(C)}
 \le C_d(1+a)^{-P-d}\exp(C_d P a^2)(1+Pa)^{d(d-1)}+o(1).
$$
Here each transverse volume is $O_d((r_i+2^d a)^{d-1})$ and the radial weight is at most a constant times $e^{-cP r_i}$ after taking out the displayed exponential. This proves boundedness by (3).

## 4. Excluding a positive limit of $Pa$

Pass to a subsequence with $Pa\to A$. Let $\gamma_K$ denote the gauge. On each open sign facet extract locally uniform limits
$$
 P(1-\gamma_K(\sigma\odot x))\longrightarrow H_\sigma(x).
$$
These functions are bounded, nonnegative and concave by (4) and convexity of the gauge. Extraction follows from local equicontinuity. Let $c=(1/d,\ldots,1/d)$ and
$$
 h_{\sigma i}=\lim_{s\uparrow1}H_\sigma((1-s)c+s e_i).
$$
The limits exist by bounded concavity, and $h_{-\sigma,i}=h_{\sigma i}$. By radial integration and bounded convergence,
$$
 A=d\,\mathbb E_{\sigma,x} H_\sigma(x)
 \ \ge\ \sum_i\bar h_i,\qquad \bar h_i=\mathbb E_\sigma h_{\sigma i}.
 \tag{5}
$$
For the inequality apply concavity to the combination with weights $x_i$ of $(1-s)c+s e_i$ and let $s\uparrow1$.

Consider a scaled column in $K$ near $e_i$, with $P r_i\to s$ and $P z_i\to z$. For every $\sigma$ with $\sigma_i=1$,
$$
 s\ge0,\qquad \sum_{j\ne i}\sigma_j z_j\le s+h_{\sigma i}. \tag{6}
$$
Indeed project the column $y$ radially onto the extended plane $\sigma\cdot y'=1$ by $y'=y/(\sigma\cdot y)$. There
$$
 P(1-\gamma_K(y'))\ge P(1-1/(\sigma\cdot y))\longrightarrow
 \sum_{j\ne i}\sigma_j z_j-s.
$$
The projection may be outside the facet, but every fixed fraction $0<u<1$ of the segment from $\sigma\odot c$ to $y'$ ends in the relative interior eventually. Use concavity of $P(1-\gamma_K)$ on that segment and nonnegativity at its start. Pass to the limit there, then let $u\uparrow1$ to obtain (6).

Denote the transverse polytope in (6) by $Q_i(s)$. Averaging its coordinate sign reflections by Minkowski addition puts the average inside the $\ell_1$ ball of radius $s+\bar h_i$ in dimension $d-1$, by averaging the inequalities. Brunn–Minkowski thus bounds its volume by that of this ball. In particular
$$
 L_i:=2^{1-d}\int_0^\infty e^{-s}|Q_i(s)|\,ds
 \ \le\ \int_0^\infty e^{-s}\frac{(s+\bar h_i)^{d-1}}{(d-1)!}\,ds
 \ \le\ e^{\bar h_i},
 \tag{7}
$$
strictly in the last step for $\bar h_i>0$ by the omitted interval $[0,\bar h_i)$. The lower limit zero here uses the maximal inscribed crosspolytope; it cannot be dropped.

In (2) for the varying body the scaled limiting domain is contained in (6). The exponential bound in §3 and $\|P z_i\|_1\le P r_i+O(1)$ permit reverse Fatou with an integrable majorant. Negative target vertices give the same factors by central symmetry. It follows that the limsup in (3) is bounded above by
$$
 e^{-A}\prod_i L_i .
$$
By (5)–(7) this is strictly less than one if $A>0$, whether or not all $\bar h_i$ vanish. Thus
$$
 p a\longrightarrow0. \tag{8}
$$

## 5. Angular kernels on the reference body

We return to $N$ samples and exponent $p$. For $k=1,\ldots,N$ let
$$
 G_k(\theta_1,\ldots,\theta_k)=Z^{-1}
 \int_{C^{N-k}} W(\theta_1,\ldots,\theta_k,y_{k+1},\ldots,y_N)^p\,d\lambda^{N-k},
 \qquad \theta_j\in\partial C .
$$
We use the following elementary facts about one variable of $W$. Holding the other points fixed, let $P_0$ be their symmetric hull. For full-dimensional $P_0$ the one-variable function is
$$
 W(y)=\sum_F c_F\max(1,|\ell_F(y)|),
 \tag{9}
$$
where $\ell_F\le1$ are the supporting facet inequalities and $c_F=|\operatorname{conv}(0,F)|/|C|$. Indeed the symmetric extension is the union of the two ordinary extensions by $y,-y$, since opposite coefficients can cancel with $0\in P_0$. Their intersection outside $P_0$ is empty: combining the two representations of the same point to cancel $y$ leaves a convex combination in $P_0$. The added pyramids give (9). Approximation by thickened symmetric polytopes handles lower-dimensional hulls for the following consequences:
$W$ is convex in that variable, $W(r\theta)$ is nondecreasing in $r>0$, and $W(r\theta)/r$ is nonincreasing. In particular
$$
 \int G_k\,d\tau(\theta_k)\le (1+p/d)G_{k-1},\qquad G_0=1,
 \tag{10}
$$
by radial integration. Differentiating the integral over $(sC)^N$ at $s=1$ gives the exact identity
$$
 \bar G:=\int G_1\,d\tau=(N+p)/N,\qquad d\nu=g\,d\tau,\qquad g=G_1/\bar G,
 \tag{11}
$$
because simultaneous dilation scales that integral by $s^{d(N+p)}$. The probability $\nu$ has a convex symmetric density in the $x$-coordinates on each sign facet, identical on all facets by sign invariance.

Here are the kernel estimates used below.

**One anchor.** On any fixed sign facet, near any vertex $i$, put $x_j=z_j/p$ for $j\ne i$, $x_i=1-\sum_{j\ne i}z_j/p$. For $z$ in any fixed bounded subset of the nonnegative orthant,
$$
 g(\sigma\odot x)\ \ge\ (1-o(1))\frac{p^{d-1}}{d!}\exp\left(-\sum_{j\ne i}z_j\right).
 \tag{12}
$$
This statement includes arbitrarily small transverse coordinates. Indeed assign $d-1$ other samples to the remaining axes and choose their signs, restricting to small fixed disjoint neighborhoods. Require all extras to lie inside the generated crosspolytope away from those neighborhoods on the scale of the chosen columns. More explicitly one may restrict the assigned columns to scaled deficits $\le L$ and the extras to $(1-p^{-1/2})C$, which lies inside that crosspolytope for large $p$ by the support-function bound. The assignments are then disjoint. Formula (2) with cutoff $L$ applies, uniformly for bounded $z$ by the determinant expansion. Taking $L\to\infty$ after the limit gives the lower constant
$$
 \frac{(N-1)_{d-1}(d!)^{d-1}p^{-d(d-1)}}{Z\bar G}
 \sim \frac{p^{d-1}}{d!}.
$$
The uniform meaning of (12) is that the liminf of the minimum ratio on each bounded chart is at least one. Integrating over these vertex charts with conditional facet density $(d-1)!$ and then increasing the chart bounds exhausts the mass one of $\nu$. Thus $(\sigma,i)$ tends to uniform signs and independent uniform vertex index, with scaled transverse coordinates tending to independent unit exponentials. Also the part of $\int G_1\,d\tau$ in which the anchored point is a generating vertex of a crosspolytope hull is $(1-o(1))\bar G$, by the very same lower bound.

**Two anchors.** The measure $G_2\,d\tau^2/p^2$ has mass tending to
$$
 \frac{d-1}{d N(N-1)}. \tag{13}
$$
Asymptotically its mass is at pairs of distinct axes with independent uniform sign patterns, uniformly distributed over ordered distinct axes. Here signs record the entire sign facet even as the point tends to a vertex.

For the lower bound repeat (12) with two fixed anchors near distinct axes. On bounded transverse charts the kernel $G_2$ is at least $1-o(1)$ times
$$
 \frac{p^{2d}}{N(N-1)(d!)^2}
 \exp(-\textstyle\sum z_j-\sum z'_j),
$$
using $(N-2)_{d-2}$ assignments and (2) for the remaining $d-2$ axes. Integration and then growth of the chart bounds give (13) as a lower bound, equally divided over signs and ordered distinct axes.

For the matching upper bound integrate with the first point anchored and the other $N-1$ points in $sC$, dividing by $Z$ and averaging the anchor over $\tau$. Call the result $J(s)$. Then $J(1)=\bar G$ and $J'(1)=d(N-1)\int G_2\,d\tau^2$ by radial differentiation. For $s<1$, scale out $s$ to obtain a factor $s^{d(N-1+p)}$ and replace the anchor $\theta$ by $\theta/s$. This does not decrease $W$; on the leading configurations of the preceding paragraph for one anchor it multiplies $W$ exactly by $1/s$, since moving that generating vertex pair outward preserves all interior extras. Writing $H_p=(1-o(1))\bar G$ for the mass of these configurations in $J(1)$, we obtain
$$
 J(s)\ge s^{d(N-1+p)}[\bar G+(s^{-p}-1)H_p].
$$
Taking the left derivative at one gives
$$
 d(N-1)\int G_2\,d\tau^2\le d(N-1+p)\bar G-p H_p,
$$
as required. The lower charts therefore exhaust the limiting mass. These arguments do not assume independence of the finite-$p$ anchors.

## 6. Removing linear motions

For each $\sigma$ choose a linear functional with coefficient vector $a_\sigma$ supporting the convex gauge $\gamma_K$ at $\sigma\odot c$, taking $a_{-\sigma}=-a_\sigma$. Thus $a_\sigma\cdot y\le\gamma_K(y)$ for every $y$, with equality at that point. By (4), $\sigma_i a_{\sigma,i}\le1$ and their average over $i$ is at least $1-O_d(a)$, so $a_\sigma=\sigma+O_d(a)$. Set
$$
 M=\mathbb E_\sigma[\sigma a_\sigma^\top]=I+O_d(a),\qquad K'=M K .
$$
The transformed supports $a'_\sigma=M^{-\top}a_\sigma$ satisfy $\mathbb E_\sigma \sigma(a'_\sigma)^\top=I$. In what follows let $\gamma=\gamma_{K'}$ and write on each sign facet
$$
 \gamma(\sigma\odot x)=1+L_\sigma(x)+R_\sigma(x),
 \qquad L_\sigma(x)=\sum_i u_{\sigma i}x_i,\qquad
 u_{\sigma i}=\sigma_i a'_{\sigma,i}-1.
 \tag{14}
$$
Here $R_\sigma$ is convex and nonnegative and vanishes at a point $c_\sigma'=c+O_d(a)$ in the facet coordinates: use the ray through $M(\sigma\odot c)$, which is in the same orthant. With
$$
 B=\max_{\sigma,i}|u_{\sigma i}|,\qquad \eta=B+\max_{\sigma,x} R_\sigma(x)
$$
we have $\eta=O_d(a)$ and $p\eta\to0$. Moreover, for $k\ne i$,
$$
 u_{-\sigma,i}=u_{\sigma i},\qquad
 \mathbb E_\sigma u_{\sigma i}=0,\qquad
 \mathbb E_\sigma u_{\sigma i}\sigma_i\sigma_k=0.
 \tag{15}
$$
Thus as a function of the $d-1$ signs $\sigma_i\sigma_k$, $k\ne i$, the array for each $i$ has vanishing constant and first-order coefficients.

Below $R,L$ denote the functions in (14) on the sign-labeled facets (null ties do not matter). Put
$$
 m_R=\int R\,d\nu,\qquad e_R=\int R\,d\tau .
$$

## 7. Paying for the convex residual

We need both of the following estimates, with $S_B=\{\sigma\odot x:\min_i x_i\le B\}$:
$$
 m_R-e_R\ge c_d\,m_R,\qquad
 m_R-e_R\ge (1-o(1))\int_{S_B}R\,d\nu,
 \tag{16}
$$
for all sufficiently late members of the sequence and some fixed $c_d>0$.

Here is the facet comparison behind them. Under uniform probability on $F$, write $r=1-d\min_i x_i$. Its mean is $(d-1)/d$ since $\Pr(r\le z)=z^{d-1}$. For symmetric convex density $g$ of mean one and any convex nonnegative function $f$ on $F$,
$$
 \int fg\ge \kappa\int f+(1-\kappa)f(c),\qquad
 \kappa=\frac{\int rg}{\int r}, \tag{17}
$$
where integrals are uniform. Also $\mathbb E[fg\mid r]\ge\mathbb E[f\mid r]\mathbb E[g\mid r]$.

For completeness, average $f$ over permutations and sort the coordinates decreasingly. Set $z_i=i(x_i-x_{i+1})$, $x_{d+1}=0$. The $z_i$ are uniform on the probability simplex by the affine chamber change of variables, and $r=\sum_{i<d}z_i$. Conditional on $r$, the partial sums of the $z_i/r$, $i<d$, omitting the final one, are order statistics of $d-2$ independent uniforms. Indeed the weights are uniform on a simplex. Increasing a partial sum transfers weight from the barycenter of the first $i+1$ coordinate vertices to that of the first $i$, increasing majorization. Thus both symmetric convex functions are nondecreasing in each independent uniform; conditional covariance is nonnegative by the scalar covariance inequality and induction. The conditional point is of the form $(1-r)c+rY$ with $Y$ independent of $r$, so the conditional averages are convex in $r$ and minimized at zero. Hence $(\mathbb E[f\mid r]-f(c))/r$ and $\mathbb E[g\mid r]$ are nondecreasing. Apply nonnegative covariance under the $r$-size-biased law to get (17). This is the facet argument of [*Sharp local simplex maximality for random-polytope volume moments*](../r206-sylvester-volume-moments/PROOF.md), §2.

Apply (17) separately on each sign facet to $f=R_\sigma$. By (12), $\kappa\to d/(d-1)$. Here $f(c)=o(\int f)$ uniformly, with the zero function understood separately. Indeed a nonnegative convex function on a fixed simplex is bounded on a small ball about the center by a constant times its mean, by averaging on small balls. On a smaller ball the same holds for the Lipschitz constant by taking chord slopes. Since $f(c'_\sigma)=0$ with $c'_\sigma\to c$, the claim follows. This proves the first estimate of (16).

The same argument applies on the inner simplex $\{\min x_i\ge B\}$ after conditioning both measures there. Its $\tau$- and $\nu$-masses tend to one, since $p B\to0$ and the transverse limits in (12) have no atom at zero. The rescaled variable $r/(1-d B)$ on this simplex still tends to one under the conditioned $\nu$, and the centers $c'_\sigma$ remain near its center. Hence the contribution to $m_R-e_R$ from outside $S_B$ is nonnegative for large $p$. Inside $S_B$ we have
$$
 \mathbb E_\tau[g\mid r]\ge c'_d p\quad(1-d B\le r\le1)
$$
with the natural conditional versions. Indeed, given $r$ and a minimum index, the remaining coordinates are $(1-r)/d$ plus $r$ times uniform coordinates on a simplex of dimension $d-2$. With probability at least a constant times $p^{-(d-2)}$, one coordinate is within $O_d(1/p)$ of one, and there $g\ge c''_d p^{d-1}$ by (12). This also works for $d=2$. The conditional covariance inequality therefore gives $\int_{S_B}R\,d\tau\le O_d(p^{-1})\int_{S_B}R\,d\nu$. This proves (16).

## 8. The quadratic gain and the layer expansion

Pass to a subsequence on which either $B=0$ always, or $B>0$ and $u_{\sigma i}/B\to A_{\sigma i}$ for all indices. In the latter case put $S=\sum_i\mathbb E_\sigma A_{\sigma i}^2>0$; in the former put $S=0$. We claim
$$
 \log\frac{M_{p,N}(K')}{Z}
 \le -d(N+p)(m_R-e_R)+\tfrac12 p^2 B^2 S
       +o(p m_R+p^2 B^2).
 \tag{18}
$$
The estimates below are along this subsequence. Vanishing $B$ means the terms involving $L$ vanish.

By (15), $\int L\,d\tau=\int L\,d\nu=0$, since the density on $F$ does not depend on the sign label. The kernel limits (12)–(13) give
$$
 \int L^2\,d\nu=B^2(S/d+o(1)),\qquad
 \iint G_2(\theta,\phi)L(\theta)L(\phi)\,d\tau(\theta)d\tau(\phi)
     =o(p^2 B^2).
 \tag{19}
$$
In the second limit the two sign patterns are independent at the leading distinct-axis configurations, and each limiting coefficient has mean zero at its axis.

Write $v=|K'|/|C|=\int\gamma^{-d}\,d\tau$. Then
$$
 -(N+p)\log v\le d(N+p)e_R
$$
by Jensen and $\log(1+x)\le x$. For the numerator expand each integral over $K'$ as the sum of the integral over $C$ and the signed radial interval $1\le r\le\gamma(\theta)^{-1}$, reversing orientation if needed. Thus
$$
 \frac{M_{p,N}(K')}{Z}=v^{-N-p}\left[1+\sum_{k=1}^N\binom Nk I_k\right],
$$
where $I_k$ uses signed intervals in the first $k$ variables, the remaining integrals over $C$, and is divided by $Z$.

Put $u=L+R$ on the facets. By (9) the one-layer term satisfies
$$
 I_1\le d\int G_1\,\frac{(1+u)^{-(p+d)}-1}{p+d}\,d\tau .
$$
Indeed for $r>1$ the integrand $W(r\theta,\ldots)^p$ is at most $r^p W(\theta,\ldots)^p$ and for $r<1$ it is at least this, with reversed integration. Taylor expansion, using $p\eta\to0$, yields
$$
 N I_1\le -d(N+p)m_R+
 \frac{d(N+p)(p+d+1)}2\int L^2\,d\nu
 +o(p m_R+p^2 B^2).
 \tag{20}
$$
Specifically $|u^2-L^2|\le 3\eta R$, and the cubic remainder after division by $p+d$ is $O_d(p^2\eta\,u^2)$.

Here are details controlling all other layers. By (9), changing any $k$ radii in the indicated intervals multiplies $W^p$ by factors between $1-O_{d,N}(p\eta)$ and $1+O_{d,N}(p\eta)$ (zero values remain zero). The signed length with radial density has expansion $-d u+O_d(\eta|u|)$. Consequently the error in replacing $I_2$ by $d^2\iint G_2\,u(\theta)u(\phi)\,d\tau^2$ is bounded by
$$
 O_{d,N}(p\eta)\iint G_2(B+R(\theta))(B+R(\phi))\,d\tau^2 .
$$
The latter integral without the prefactor is $O_{d,N}(p^2 B^2+p^2\eta m_R)$ by (10) and (11): the constant term costs $O(p^2 B^2)$, and every term with a residual is bounded using $\int G_1R\,d\tau=\bar G m_R$ after bounding the other factor by $O(\eta)$. Thus terms with a residual are already $o(p m_R)$ and the two-layer term is $o(p m_R+p^2 B^2)$ by (19). For $k\ge3$ the same absolute bound gains $O_{d,N}((p\eta)^{k-2})$ by (10), bounding each extra interval by $O_d(\eta)$. This controls all layers also when the linear perturbation is much smaller than the maximum residual. Apply $\log(1+x)\le x$ to the positive bracket and use (19)–(20) to prove (18).

## 9. Forced cost across sign facets

The assumed competing moments make the left side of (18) nonnegative. By (16), if $B=0$ this is impossible unless $m_R=0$, which would give $K'=C$ since $g>0$ and $R$ is continuous on each facet. Otherwise (16) and (18) imply
$$
 m_R=O(pB^2). \tag{21}
$$
We next prove the sharper lower estimate
$$
 \liminf\frac{\int_{S_B}R\,d\nu}{pB^2}
 \ \ge\ \frac1{8d}\sum_i\sum_{k\ne i}
      \mathbb E_\sigma (A_{\sigma^{(k)},i}-A_{\sigma i})^2 ,
 \tag{22}
$$
where $\sigma^{(k)}$ flips the $k$-th sign.

Fix a sign facet $\sigma$, a vertex $i$, a coordinate $k\ne i$, and a fixed $T>0$. Use the region
$$
 x_k=B v,\quad 0<v<1,\qquad
 x_j=z_j/p,\quad pB<z_j<T\quad (j\ne i,k),\qquad
 x_i=1-\sum_{j\ne i}x_j .
$$
For large $p$ these regions are disjoint for distinct $i,k$ on that facet and lie in $S_B$. The support $a'_{\sigma^{(k)}}$ is a global lower bound for the gauge. Subtracting the support of $\sigma$ gives
$$
 \begin{aligned}
 R_\sigma(x)&\ge
 \left[\sum_{j\ne k}(u_{\sigma^{(k)},j}-u_{\sigma j})x_j
             -(2+u_{\sigma^{(k)},k}+u_{\sigma k})x_k\right]_+\\
 &\ge B\,\big[A_{\sigma^{(k)},i}-A_{\sigma i}-2v-o(1)\big]_+ .
 \end{aligned}
$$
The errors in the second line are uniform on the region since $x_i\to1$. By (12), the $\nu$ density conditional on the sign label in coordinates $(x_j)_{j\ne i}$ is at least $(1-o(1)) p^{d-1}e^{-\sum_{j\ne i,k}z_j}/d$, using $pB\to0$. The coordinate Jacobian is $B p^{-(d-2)}$. Integrate, divide by $pB^2$, and let $T\to\infty$. For each difference $a_*=A_{\sigma^{(k)},i}-A_{\sigma i}$, $|a_*|\le2$, and
$$
 \int_0^1(a_*-2v)_+\,dv=(a_*)_+^2/4 .
$$
Averaging over signs pairs the two opposite differences, giving the factor $1/8$ in (22).

For fixed $i$, write $A_{\sigma i}$ in the orthonormal basis of products of the independent signs $\sigma_i\sigma_k$, $k\ne i$. This is possible by antipodal invariance in (15), and (15) removes the products of degrees zero and one. Flipping the $k$-th sign changes each product containing it by a factor $-1$. Consequently
$$
 \sum_{k\ne i}\mathbb E_\sigma(A_{\sigma^{(k)},i}-A_{\sigma i})^2
 \ \ge\ 8\,\mathbb E_\sigma A_{\sigma i}^2,
$$
since a product of degree $j$ contributes $4j$ times the square of its coefficient. In dimension two there are no such higher products, already excluding $B>0$. In all cases with $B>0$, (16), (21) and (22), substituted in (18) after division by $p^2 B^2$, give
$$
 0\le -S+\tfrac12 S<0.
$$
This contradiction proves the theorem. $\square$
