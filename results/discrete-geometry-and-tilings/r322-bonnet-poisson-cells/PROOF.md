# Spherical limit shapes for Poisson cells with many facets

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

## 1. Statement

Fix $d\ge2$ and $\beta\ge1$. Write $B$ for the unit ball, $\kappa_d=|B|$, $\sigma$ for surface measure on $S^{d-1}$, $S=d\kappa_d$, and $\bar\sigma=\sigma/S$. Let

$$
 \mu(du\,dt)=\beta t^{\beta-1}\,dt\,d\bar\sigma(u),\qquad t>0.
$$

For a Poisson process of intensity $\gamma\mu$, $\gamma>0$, put

$$
 Z=\bigcap_{(u,t)}\{x:\langle x,u\rangle\le t\},\qquad
 \Phi(L)=\int h_L(u)^\beta\,d\bar\sigma(u)\quad(0\in L),
$$

where $h_L$ is the support function. Write $N$ for the number of facets of $Z$. When $\beta=1$ the process of unoriented hyperplanes is stationary isotropic, and $\Phi$ is half mean width, translation invariant. In this case our conclusions hold both for the zero cell and for the stationary **typical cell**. For $\beta=d$, $Z$ is the **typical Poisson–Voronoi cell** with nucleus at the origin and seed intensity $\rho=\gamma/(2^d\kappa_d)$, by the Poisson Palm property and the change of variables from a competing seed $2tu$ to its bisecting plane.

Use $a=2/(d-1)$, $p=(1+a)^{-1}$ and $c_d$ from the [convex-position argument](../r321-barany-convex-position/PROOF.md), specifically its paraboloid replication constant in §1. Define

$$
 D_\beta=\beta c_d S^a,\qquad
 Y=\begin{cases}(Z-\operatorname{centroid}Z)/\Phi(Z),&\beta=1,\\
 Z/\Phi(Z)^{1/\beta},&\beta>1.\end{cases}
$$

**Theorem.** For every fixed $\varepsilon>0$,

$$
\begin{aligned}
\log\mathbb P(N=n)&=-a n\log n+n\log D_\beta+o(n),\\
\mathbb P(d_H(Y,B)\ge\varepsilon\mid N=n)&\le \exp(-c_\varepsilon n),\\
\log\mathbb P(\gamma\Phi(Z)>x)&=-x+p^{-1}(D_\beta e^{-a}x)^p+o(x^p),\\
\mathbb P(d_H(Y,B)\ge\varepsilon\mid\gamma\Phi(Z)>x)&\le\exp(-c'_\varepsilon x^p)
\end{aligned}\tag{1}
$$

for all sufficiently large $n$ or $x$, with positive constants in the inequalities.

The second line at $\beta=1$ gives the conjecture in [Bonnet's 2016 thesis, §1.3, p. 4](https://osnadocs.ub.uni-osnabrueck.de/bitstream/urn%3Anbn%3Ade%3Agbv%3A700-2017021715545/6/thesis_bonnet.pdf). The fourth treats the isotropic large-content question there. See also [Bonnet, Calka and Reitzner (2018), pp. 205–207](https://arxiv.org/pdf/1608.07979#page=3). The first line identifies the linear term for isotropic cells but **does not** give their proposed logarithmic remainder. No claim is made for arbitrary directional measures.

In the Voronoi model the first line gives the leading and linear log terms of the form predicted heuristically by [Hilhorst (2009), §2](https://arxiv.org/abs/0906.4449), not a full relative equivalent. The shape and scale results below also give the leading conditional volume and surface area predictions of [Hilhorst and Lazar (2014), §2](https://arxiv.org/abs/1406.3696).

## 2. From Poisson counts to an ordered configuration integral

For an ordered $n$-tuple of planes write $P$ for the intersection of their origin-side halfspaces. Call a tuple admissible if $P$ is a bounded full-dimensional polytope and each of the $n$ planes gives a distinct facet. We also allow a fixed full-dimensional simplicial cone $C$ at the origin as an additional constraint $P\subset C$, meaning $P$ is formed by intersecting the same halfspaces **with** $C$. Its $d$ faces through the origin then remain facets locally because all $t_i>0$. They are not counted among the $n$ free planes. Write $C=\mathbb R^d$ in the unpinned case.

For any measurable dilation-invariant condition $\mathcal A$ on $P$, set

$$
 I_n(C,\mathcal A)=
 \int {\bf1}\{\text{admissible},\ P\in\mathcal A,\ \Phi(P)\le1\}\,d\mu^n .
$$

The Poisson intersection with $C$ has exactly $n$ free facets and satisfies $\mathcal A$ with probability **equal to** $I_n(C,\mathcal A)$. Conditional on this event, $\gamma\Phi$ has the $\operatorname{Gamma}(n,1)$ law whenever the event has positive probability.

Indeed the intersection is a.s. bounded (a finite set of small direction caps positively spans, and each contains a point at finite offset) and locally finite in its relevant planes. The offsets are diffuse; ties, duplicate planes and accidental extra contacts are null. By the multivariate Mecke formula the required probability is

$$
 \frac{\gamma^n}{n!}\int {\bf1}\{\text{admissible},\ P\in\mathcal A\}
 \exp(-\gamma\Phi(P))\,d\mu^n.
$$

The exponent is the void cost of all additional planes cutting $P$. The integral measure before the exponential has cumulative mass $x^n I_n(C,\mathcal A)$ up to $\Phi=x$, since scaling offsets by $x^{1/\beta}$ multiplies each factor by $x$. This gives both assertions by gamma integration. The cumulative mass is finite: $\Phi(P)\le1$ and $0\in P$ bound the radius by a constant depending on $d,\beta$, since a point $Re\in P$ gives $h_P(u)\ge R\langle e,u\rangle_+$. Thus all active offsets are bounded.

## 3. Upper bound on the space of support functions

The family $\mathcal L$ of all compact convex $L$ containing 0 with $\Phi(L)\le1$ is Hausdorff compact by the radius bound and continuity. Include lower-dimensional sets. Let $S_L$ be the surface area measure, defined on these as usual by weak continuity.

Partition directions up to null sets into $2d$ charts according to the largest absolute coordinate and its sign. After permuting and reflecting coordinates, a chart is

$$
 u=(x,1)/s,\qquad x\in(-1,1)^m,\quad m=d-1,\qquad s=\sqrt{1+|x|^2}.
$$

Put $z=st$, $g_L(x)=h_L((x,1))=s h_L(u)$. These convex functions on $\mathbb R^m$ are uniformly Lipschitz for $L\in\mathcal L$. The Jacobian gives

$$
 d\mu=b(x,z)\,dx\,dz,\qquad
 b(x,z)=\frac{\beta}{S}(z/s)^{\beta-1}s^{-(d+1)},\qquad z\ge0. \tag{2}
$$

For $\beta=1$ take the power at zero to be 1. This density is continuous and bounded on the relevant compact boxes. Every active plane has $z_i=g_P(x_i)$. A point $y_i$ in the relative interior of its facet furnishes slope $y'_i$ (first $m$ coordinates) in $\partial g_P(x_i)$ which is strictly supporting against every other free plane in this chart:

$$
 z_j> z_i+y'_i\cdot(x_j-x_i),\qquad j\ne i.
$$

This is true with or without the pinned constraints.

Let $H_L=D^2 g_L$ at Alexandrov points. Define a measurable function $f_L$ almost everywhere on the sphere using these charts by

$$
 f_L(u)=s^{d+1}\det H_L(x).
$$

For $L\in\mathcal L$ let $v_n(L,r)$ be the **supremum over fixed cones** $C$ (including the unpinned case) of the integral with $\Phi(P)\le1$ and $d_H(P,L)<r$ in place of $\mathcal A$. Then

$$
 \inf_{r>0}\ \limsup_n n^a v_n(L,r)^{1/n}
 \le c_d\,\mathcal I(L)^{1/p},\qquad
 \mathcal I(L)=\left(\frac{\beta}{S}\right)^p
 \int h_L^{p(\beta-1)} f_L^{1/(d+1)}\,d\sigma.
 \tag{3}
$$

Here are details of the transfer from the convex-position argument, to make the uniformity and the weight explicit. For fixed $L$ in each chart apply the quadratic patch selection of [§2 there](../r321-barany-convex-position/PROOF.md) to $g_L$ on $(-1,1)^m$. Only the graph version of that selection is needed: the charts here already have disjoint direction interiors. Cover all except base volume $<\delta$ with finitely many disjoint parallelepipeds. This works also for degenerate $L$, since $g_L$ is still finite and convex. Choose the singular patches with sum of $J^p<\delta$, and the positive patches with arbitrarily small graph and subgradient errors against the standard quadratic after normalization.

When $P$ is sufficiently close to $L$, $g_P$ is uniformly close to $g_L$ even on the doubled bases, because support functions converge locally uniformly. In the fixed normalized coordinates this remains true, so the two-sided difference-quotient estimate of the companion proof places the positive-patch tuples in $Z_k(t)$ for any prescribed tolerance $t>0$ if the original errors were taken small enough. Their upper constants in (2) of that proof are bounded by $J\overline C(Z(t))$ times the maximum density on the patch tube. Make these densities differ from $b(x,g_L(x))$ on the respective bases by at most $\delta$, using uniform continuity, small patches and then sufficiently small $r$. The sum of the $p$-th powers of the weighted Jacobians thus differs by $o(1)$ as $\delta\to0$ from at most

$$
\sum_{\rm charts}\int b(x,g_L(x))^p(\det H_L(x))^{1/(d+1)}\,dx.
$$

Indeed $J^p$ equals base volume times the determinant density at the center on each positive patch; the selection uses Lebesgue points with arbitrarily small average absolute error, and the total integral of the determinant density is finite by the trace estimate in the companion proof. The singular classes cost $O(\delta)$ after taking $p$-th powers, by their bounded normalized boxes. Residual classes cost $O(\delta^p)$, by the small-projection bound with the uniform slope and density bounds. All these estimates are simultaneous for every cone since the class volumes and allocation upper bounds do not involve $C$. Sum by multinomial allocation. Sending $\delta\downarrow0$ and then $t\downarrow0$ proves (3), since $d\sigma=s^{-d}\,dx$ and $(d+1)p=m$.

## 4. The extremal shape

We use the measure inequality

$$
 f_L\,d\sigma\le dS_L . \tag{4}
$$

For completeness, in a chart let $g_\eta=g_L+\eta s$ be the function for $L+\eta B$, $\eta>0$. At second-order points of $g_L$ the map

$$
 y_\eta(x)=(\nabla g_\eta(x),\,g_\eta(x)-x\cdot\nabla g_\eta(x))
$$

is the unique contact point for direction $u$ on $L+\eta B$. It is injective on these points: a point of the parallel boundary has a unique normal, by uniqueness of nearest-point projection onto $L$. Its derivative along this set has matrix with top block $H_\eta=D^2g_\eta$ and bottom row $-x^\top H_\eta$, so its $m$-dimensional Jacobian is $s\det H_\eta$.

To justify the area formula here, a second-order expansion at $x$ implies $\nabla g_\eta(x+h)=\nabla g_\eta(x)+H_\eta(x)h+o(|h|)$ along differentiability points: rescale by $|h|$ on a ball of radius $2|h|$ and bound subgradients by two-sided difference quotients as in the companion proof. Thus $y_\eta$ is pointwise Lipschitz on this set, which splits into countably many Lipschitz pieces by bounding the pointwise constant and reciprocal radius and subdividing into small cubes. Equivalently one can impose a uniform quadratic remainder bound on rational increments near each center in (6) of that proof, together with a Hessian bound, obtaining measurable pieces and a Lipschitz bound by convexity. On each piece take a Lipschitz extension; its derivative at almost every density point agrees with the displayed derivative. The ordinary area formula on disjoint pieces therefore gives for every nonnegative continuous test function $\psi$

$$
\int\psi\,dS_{L+\eta B}
 \ \ge\ \sum_{\rm charts}\int \psi(u(x))s\,\det H_\eta(x)\,dx
 \ \ge\ \sum_{\rm charts}\int \psi(u(x))s\,\det H_L(x)\,dx.
$$

Images of distinct chart interiors are disjoint by uniqueness of the normal. Let $\eta\downarrow0$ and use weak continuity of surface area measures. This proves (4) since $s\,dx=s^{d+1}d\sigma$.

Write $\langle\cdot\rangle$ for spherical probability average. By (4) and the Alexandrov–Fenchel inequalities,

$$
 \langle f_L\rangle\le S_L(S^{d-1})/S
 \le \langle h_L\rangle^{d-1}\le\Phi(L)^{(d-1)/\beta}\le1. \tag{5}
$$

Indeed $v_j=V(L[j],B[d-j])/\kappa_d$ is log-concave with $v_0=1$, $v_1=\langle h_L\rangle$, and $v_{d-1}=S_L(S^{d-1})/S$, by the mixed volume formulas. Lower-dimensional cases follow by continuity.

Hölder with exponents $d+1$ and $(d+1)/d$ now gives, with $b_*=(d-1)(\beta-1)/d<\beta$,

$$
\langle h_L^{p(\beta-1)} f_L^{1/(d+1)}\rangle
\le \langle f_L\rangle^{1/(d+1)}
   \langle h_L^{b_*}\rangle^{d/(d+1)}
\le1. \tag{6}
$$

For $\beta>1$, equality forces $h_L$ constant, hence $L=B$, since $\langle h_L^\beta\rangle\le1$. For $\beta=1$ the second factor is 1. Strict concavity then forces $f_L=1$ almost everywhere, and equality of total masses in (4) implies $S_L=\sigma$. This excludes lower-dimensional sets (their area measures vanish or are concentrated on two antipodal directions); Minkowski uniqueness gives a translate of $B$. Conversely all allowed unit balls of these forms give equality.

Consequently $c_d\mathcal I(L)^{1/p}\le \beta c_d S^{1/p-1}=D_\beta$. Use (3) and a finite subcover of $\mathcal L$ to deduce

$$
 \limsup_n n^a \left(\sup_C I_n(C,\mathrm{all})\right)^{1/n}\le D_\beta. \tag{7}
$$

If the event requires $d_H(Y(P),B)\ge\varepsilon$ with $Y$ as in §1, the inequality is strict. Indeed the closure within $\mathcal L$ of these bad polytopes misses every maximizing ball, since normalization and the centroid are continuous at a full-dimensional ball. At each point of this compact closure use (3) with a bound strictly below $D_\beta$, then take a finite subcover. This argument does not require $f_L$ to vary continuously with $L$.

## 5. Matching lower bound and typical cells

For the unpinned integral map each plane to $\xi=u/t$. Polar coordinates give

$$
 d\mu=\frac{\beta}{S}|\xi|^{-d-\beta}\,d\xi .
$$

Fix $R>1$. Use convex-position configurations in $RB$ whose hull is within $(R-1)/2$ of $RB$ in Hausdorff distance. Their hull contains $B$, so its polar $P$ is bounded, all the constraints are active and $\Phi(P)\le1$. The density is at least $(\beta/S)R^{-d-\beta}$. By the open lower bound in (1) of the companion proof, their contribution gives

$$
 \liminf_n n^a I_n(\mathbb R^d,\mathrm{all})^{1/n}
 \ge (\beta/S)R^{-d-\beta}\,c_d\,\Omega(RB)^{1/p}.
$$

Let $R\downarrow1$ and use $\Omega(B)=S$. This matches (7). Together with its strict bad-shape version and §2 it proves the first two lines of (1) for the zero-cell models.

We check the stationary typical cell separately; a direct appeal to volume bias for the **upper** bound would be insufficient because thin cells might have very small volume. Let $\beta=1$, let $Z_0$ denote the zero cell and $T$ the typical cell, and let $\lambda$ be the intensity of cells. For translation-invariant nonnegative $G$,

$$
 \mathbb E G(Z_0)=\lambda\,\mathbb E[|T|G(T)]. \tag{8}
$$

This is the stationary volume-bias identity: integrate over the location of the origin in each cell using the Campbell formula for the cell centers. Conversely, use $G/|\cdot|$ in (8). Since $\gamma\Phi(Z_0)$ given $N=n$ is independent of normalized shape and has law $\operatorname{Gamma}(n,1)$, weighting by $|Z_0|^{-1}=\Phi(Z_0)^{-d}|Y(Z_0)|^{-1}$ gives conditional scale $\operatorname{Gamma}(n-d,1)$ for $T$, again independent of normalized shape. Here $n\ge d+1$, and the weighted joint mass is finite by (8). In particular $|T|\le C_d\Phi(T)^d$ by the radius bound after translation, and

$$
 \mathbb P(N(Z_0)=n)\le C\, n^d\,\mathbb P(N(T)=n),
$$

using the gamma moment. This proves the matching typical-cell lower bound.

For an upper bound choose one vertex per cell by a translation-covariant rule, for example lexicographic minimum. The expected number of chosen vertices with any translation-invariant cell property in a window of volume 1 equals $\lambda$ times the typical probability of that property. This follows by shifting each cell center by its marked displacement and applying Campbell's formula. Bound this count by all incidences of vertices in the window and incident cells with the property. Almost surely each vertex is the intersection of exactly $d$ process planes and has $2^d$ incident cones. Apply the multivariate Mecke formula to the defining $d$ planes. For each fixed tuple, translate its intersection to the origin. The remaining planes are an independent stationary process, and the cell incident in each cone is precisely the intersection considered in §2, with $n-d$ free facets for an $n$-faceted cell. The expected vertex count in the window is finite (take a bounded window, and only tuples of planes meeting it matter). Thus for either the unrestricted or bad-shape event $\mathcal A$,

$$
 \mathbb P(N(T)=n,\ T\in\mathcal A)
 \le C'\sup_C I_{n-d}(C,\mathcal A).
$$

The fixed shift from $n$ to $n-d$ does not change the normalized upper root bound, since $n^a(n-d)^{-a(n-d)/n}\to1$. This gives the first two lines for $T$ as well.

## 6. Large content and the Voronoi scale

Write $h=0$ for the zero-cell models and $h=d$ for the stationary typical cell. If $b_n$ denotes the probability of $n$ facets together with a normalized-shape condition, the corresponding probability with $\gamma\Phi>x$ is

$$
 \sum_{n\ge d+1}b_n e^{-x}\sum_{j=0}^{n-h-1}\frac{x^j}{j!}. \tag{9}
$$

For $n\le x/2$ the inner sum is between its last term and twice that term. Uniformly here for $x$ large the log of the last term is $n\log(ex/n)+O_d(\log x)$, by Stirling. If $\limsup n^a b_n^{1/n}\le D$, then for fixed $\delta>0$ the terms above a fixed cutoff have $b_n\le((D+\delta)n^{-a})^n$. The part $n>x/2$ is thus at most $\exp(-c x\log x)$, using that the gamma tail is at most 1. The finitely many small orders contribute only a polynomial times $e^{-x}$. For the other terms maximize

$$
 n\log(e x(D+\delta)n^{-1-a})
$$

over positive real $n$: the maximum is $p^{-1}((D+\delta)e^{-a}x)^p$ at $n=((D+\delta)e^{-a}x)^p=o(x)$. The number of terms costs $O(\log x)$ on the log scale. When the normalized root converges to $D>0$, the nearest integer to the optimum with $D-\delta>0$ gives the corresponding lower bound. Now let $\delta\downarrow0$. Apply this first to all shapes, then to the strictly smaller upper bound for bad shapes, proving the last two lines of (1). The same proof, omitting the inner sum and using the gamma density instead, gives concentration under the density-defined conditioning at an exact large content.

In the Voronoi case put $R_n=(n/(2^d\kappa_d\rho))^{1/d}$. Conditional on $N=n$, the gamma law gives $\gamma\Phi/n\to1$ in every fixed positive moment and in probability. Hence $Z/R_n\to B$ in conditional probability for the Hausdorff distance. The normalized shape has uniformly bounded radius, and all moments of the scale divided by its natural order are bounded. Volume and surface area are continuous on convex bodies in the Hausdorff metric. Uniform integrability therefore gives

$$
 \mathbb E[|Z|\mid N=n]\sim\frac n{2^d\rho},
 \qquad
 \mathbb E[\mathcal H^{d-1}(\partial Z)\mid N=n]\sim S R_n^{d-1}.
$$

These statements concern the cell, not a random individual face, and do not determine fluctuation scales.

## Background references

* G. Bonnet, [Poisson hyperplane tessellation: Asymptotic probabilities of the zero and typical cells](https://osnadocs.ub.uni-osnabrueck.de/bitstream/urn%3Anbn%3Ade%3Agbv%3A700-2017021715545/6/thesis_bonnet.pdf), Osnabrück dissertation, December 2016, §§1.1–1.3. His offset intensity omits the factor $\beta$, absorbed here into $\gamma$; for the stated stationary conjecture $\beta=1$ the normalizations agree.
* G. Bonnet, P. Calka and M. Reitzner, [Cells with many facets in a Poisson hyperplane tessellation](https://doi.org/10.1016/j.aim.2017.11.016), *Advances in Mathematics* 324 (2018), 203–240.
* H. J. Hilhorst, [Heuristic theory for many-faced $d$-dimensional Poisson–Voronoi cells](https://arxiv.org/abs/0906.4449) (2009), §2; H. J. Hilhorst and E. A. Lazar, [Many-faced cells and many-edged faces in 3D Poisson–Voronoi tessellations](https://arxiv.org/abs/1406.3696) (2014), §2.
* G. Last and M. Penrose, [Lectures on the Poisson Process](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf), Theorem 4.4 (multivariate Mecke formula), and the Palm and Voronoi chapters. See also R. Schneider and W. Weil, *Stochastic and Integral Geometry* (2008), §10.4.
* R. Schneider, [Convex Bodies: The Brunn–Minkowski Theory](https://www.cambridge.org/core/books/convex-bodies-the-brunnminkowski-theory/400F6173EE613859F144E9598DDD8BDF), second edition, 2014, for surface area measure, mixed volumes, Alexandrov–Fenchel and Minkowski uniqueness.
