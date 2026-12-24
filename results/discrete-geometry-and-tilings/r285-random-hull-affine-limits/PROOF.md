# Affine-surface-area limits and eventual signs of the expected face differences

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r285.md). This is an internal proof and literature review, not external peer review or formal verification.

Let $K\subset\mathbb R^d$ be a fixed convex body of volume one, $d\ge2$. Let $P_n$ be the convex hull of either $n$ independent uniform samples or the points of a Poisson process of intensity $n$ on $K$. Write
$$
 X_n=\big(n(1-|P_n|), f_0(P_n),\ldots,f_{d-1}(P_n)\big),\quad
 \alpha=\frac{d-1}{d+1},\quad
 \Omega(K)=\int_{\partial K}\kappa(p)^{1/(d+1)}\,dS(p)
$$
for the statistics and the affine surface area, using generalized Gauss curvature and surface measure. Face counts count nonempty faces, including a lower-dimensional hull itself in its own dimension; an empty hull has zero volume and counts.

**Theorem 1.** There are a universal vector $b_d$ and matrix $\Gamma_d$ with positive vector entries and positive matrix diagonal such that, for *every* fixed $K$ in both models,
$$
 n^{-\alpha}\mathbb E X_n\longrightarrow\Omega(K)b_d,\qquad
 n^{-\alpha}\operatorname{Cov} X_n\longrightarrow\Omega(K)\Gamma_d.
 \tag{1}
$$
The second formula is a little-$o$ estimate if $\Omega(K)=0$, not a positive equivalent in that case. These are not estimates uniform over a changing sequence of bodies.

**Theorem 2.** In the fixed-size model let $a_i(n)=\mathbb E f_i(P_n)$ and $\Delta a(n)=a(n+1)-a(n)$. For every fixed integer $l\ge1$ and $0\le i<d$:

* If $\Omega(K)>0$, then for $c_i(K)=\lim n^{-\alpha}a_i(n)>0$,
$$
 \Delta^l a_i(n)\sim c_i(K)\,\alpha(\alpha-1)\cdots(\alpha-l+1)n^{\alpha-l}.
 \tag{2}
$$
* If $K$ is a polytope, then for $b_i(K)=\lim a_i(n)/(\log n)^{d-1}>0$,
$$
 \Delta^l a_i(n)\sim
 b_i(K)(d-1)(-1)^{l-1}(l-1)!\frac{(\log n)^{d-2}}{n^l}.
 \tag{3}
$$

In particular the expected number of faces of **each dimension** is eventually strictly increasing in both classes, and its differences of each fixed order eventually have alternating signs. The thresholds may depend on the body and the order. We do not assert this for the remaining class of zero-affine-area nonpolytopes, nor for all finite sample sizes.

**Context.** [Schütt](https://arxiv.org/abs/math/9302210) established the general-body first-order missing-volume result, hence also the vertex equivalent when $\Omega(K)>0$ by Efron's identity. See [Reitzner](https://www.sciencedirect.com/science/article/pii/S0001870804000775) for expected face counts and [Calka–Yukich](https://arxiv.org/abs/1206.4975) for smooth variance asymptotics. The focus of (1) is the full covariance law without smoothness. On expected-face monotonicity, [Devillers–Glisse–Goaoc–Moroz–Reitzner, Theorem 2](https://arxiv.org/pdf/1211.7020#page=6) prove eventual monotonicity for the two highest face counts under smoothness; their [p. 11](https://arxiv.org/pdf/1211.7020#page=11) explains why their growth-based criterion does not handle polytopes. Their planar result and [Aiger's three-dimensional result](https://arxiv.org/abs/2612.05819) are for all admissible sample sizes, unlike (2)–(3). Our argument is based on fluctuations at a single insertion, tightness from the classical floating-body law, and smooth interpolation of an averaged local count.

We refer below to the bundled [Common-cap bounds and fixed-count transfer](LOCAL-ESTIMATES.md) as U, and [Flag-additive variance constants for random polytopes in arbitrary polytopes](../r215-random-polytope-flag-expansions/PROOF.md) as F. The specific estimates needed are restated where used.

## 1. Insertion and uniform truncation

For $x\in K$ denote by $D_x$ the change in $X_n$ on inserting $x$ into a Poisson sample of intensity $n$, without changing that scale. Let $B_x$ have first coordinate the indicator of $x$ outside the old hull and the subsequent coordinates the numbers of $i$-faces incident to the newly inserted vertex divided by $i+1$ (zero if it is not a vertex). For $u\in[0,1]$ use two copies sharing a Poisson sample of intensity $un$, with independent private samples of intensity $(1-u)n$, all three inputs independent. By F §1,
$$
 (\mathbb E_{\rm Pois} X_n,\operatorname{Cov}_{\rm Pois} X_n)
 =n\int_K G_n(x)\,dx,\qquad
 G_n(x)=\left(\mathbb E B_x,\ \int_0^1\mathbb E[D_x^1\otimes D_x^2]\,du\right).
 \tag{4}
$$
For the mean, shift the point count in the Poisson series and count each face by its vertices, with Fubini for missing volume. For covariance, differentiate the expected product of the two statistics with respect to $u$: inserting a common point and subtracting the two separate increments leaves just the product of increments. Polynomial count bounds justify the differentiation. Neither identity requires a polytope as container.

Write $v(x)$ for the minimum volume of a cap containing $x$, $W(t)=\{x\in K:v(x)\le t\}$, $w(t)=|W(t)|$, $m=nw(1/n)$. In the following estimates $m=O_d(n^\alpha)$ by the classical wet-part upper bound. For any fixed $0<b<1<A$, with uniform constants except where indicated,
$$
 \begin{split}
 n\int_{nv<b}|G_n(x)|\,dx &\le C b^\delta m+o(1),\\
 n\int_{nv>A}|G_n(x)|\,dx &\le C e^{-c A} m+o(1),\\
 \sup_{nv\ge b}|G_n(x)| &\le C_b .
 \end{split}
 \tag{5}
$$
Here matrix and vector norms can be any fixed coordinate norms, and $\delta>0$ is dimensional.

For details, use U §§2–3. If $H_j(x)$ counts visible facets with exterior cap volumes in $(t/2,t]$ for $t=2^j/n$, $j\ge0$ (include all smaller volumes at $j=0$), then on $n/2\le N\le2n$ both insertion vectors have norm at most $C\sum_j(1+nt)H_j(x)$. Indeed incident faces are subfaces of cones from $x$ over horizon ridges of visible facets, and added volume is a sum over visible pyramids. The contribution to $G_n$ is bounded by the second moment of this majorant up to constants, since it is either zero or at least one before squaring, and Cauchy–Schwarz applies to the product. The exceptional counts are exponentially negligible by polynomial count bounds. The ordered-pair calculation of U (13) gives
$$
 \int_{nv\le b}\mathbb E[H_j(x)^2\mid N]\,dx
 \le C(1+nt)^{2d}e^{-cnt}(b/(nt))^\delta w(t)
$$
for $t\le 2^{-d-1}$, with the same bound without the depth factor when integrating over all $K$ for any $t$. The first uses the positive operator gain U (7)–(9). Summing square roots with the weights $1+nt$ proves the first two estimates using $w(t)\le C(nt)^d w(1/n)$ for $t\ge1/n$: when $nv>A$, only $nt>A$ can contribute. For the last estimate, the pointwise calculation before integration in U (13) bounds the conditional second moment by
$$
 C(1+nt)^{2d}e^{-cnt}\left[(V_t(x)/t)^2+V_t(x)/t\right],
$$
where $V_t(x)$ is the volume of points sharing a cap of volume $\le t$ with $x$. By U (4)–(5), $V_t(x)/t\le C(t/v(x))^{d-1}$ on $W(t)$ and it is zero elsewhere. This proves (5). In particular these estimates control the rare points that would not be uniformly covered by a smooth boundary argument.

## 2. Blow-up and wet-part tightness

Place zero in the interior of $K$. At surface-almost every $p$ there is a unique outer normal $\nu$ and a second-order expansion of the boundary as a graph of inward height over its tangent plane, by Alexandrov's theorem:
$$
 h_p(z)=\tfrac12 z^\top L_p z+o(|z|^2),\qquad
 L_p\succeq0,\quad \det L_p=\kappa(p).
$$
Write $a_p=p\cdot\nu>0$. For $\rho=n^{-1/(d+1)}$ and $0<s<\rho^{-2}$ put $x=(1-\rho^2 s)p$. The radial change of variables gives
$$
 n^{1-\alpha}\,dx=a_p(1-\rho^2s)^{d-1}\,ds\,dS(p).
 \tag{6}
$$
Indeed in each Lipschitz boundary chart the radial derivative is proportional to $p$ and the tangential derivatives acquire the common factor $1-\rho^2s$. The radial representation is unique off the origin.

Use tangent coordinates at $p$ but center the rescaled chart at $x$:
$$
 (z,h)\longmapsto x+\rho z-\rho^2 h\nu,\qquad z\in\nu^\perp .
$$
The Jacobian is $1/n$. For fixed $s>0$ the rescaled bodies converge on every bounded box, in volume of symmetric difference, to
$$
 T(p,s)=\{(z,h):h\ge \tfrac12 z^\top L_p z-sa_p\}.
 \tag{7}
$$
The tangential shift of $x$ is $O(\rho^2 s)$ and disappears on scaling by $\rho$; the graph expansion gives uniform convergence of the heights on bounded horizontal sets. A fixed neighborhood of the graph on its inward side is in $K$ locally. Thus the rescaled bodies and the limit contain a common ball about zero for large $n$, possibly depending on $p,s$.

We have the pointwise limit
$$
 n v(x)\ \longrightarrow\
 V(p,s):=\begin{cases}
 c_d(sa_p)^{(d+1)/2}/\sqrt{\kappa(p)},&\kappa(p)>0,\\
 +\infty,&\kappa(p)=0,
 \end{cases}
 \qquad c_d=\frac{2^{(d+1)/2}|B^{d-1}|}{d+1},
 \tag{8}
$$
where $B^{d-1}$ is the Euclidean unit ball. Indeed, take a convergent subsequence of minimizing unit normals in the rescaled chart. On bounded boxes the cap volumes converge to the corresponding halfspace intersections in (7); exhausting boxes gives the lower limit bound by the minimum volume in (7). If $L_p$ has a null direction every halfspace through zero cuts infinite volume, since (7) contains a ball plus the whole line in that direction. For positive definite $L_p$, a finite cut must have the form $h\le b\cdot z$ for a plane through zero. Completing the square shows its volume is minimized by $b=0$ and integration gives (8). For the upper bound in that case, use the horizontal cut in the actual bodies. The support plane at $p$ contacts $K$ only at $p$ (otherwise there is a boundary segment contradicting positive definiteness). Thus this shrinking cut is local, and a quadratic lower bound on the boundary height confines it to a bounded rescaled box. This gives its volume limit.

The classical [Schütt–Werner floating body theorem, p. 276](https://case.edu/artsci/math/werner/publications/ConvFloatB.pdf#page=2) reads, in cap volume $t$,
$$
 t^{-2/(d+1)} w(t)\ \longrightarrow\ c_d^{-2/(d+1)}\Omega(K).
$$
Their cap-volume parameter is the $(d+1)/2$ power of their small variable. Strict versus weak inequalities in the wet part do not matter, by sandwiching with $(1\pm\epsilon)t$. For fixed $A>0$ this theorem and (6) imply the following **$L^1$ convergence** on $\partial K\times(0,\infty)$:
$$
 J_{n,A}:=a_p(1-\rho^2s)_+^{d-1}{\bf1}_{\{s<\rho^{-2},\ n v((1-\rho^2s)p)\le A\}}
 \ \longrightarrow\ a_p\,{\bf1}_{\{V(p,s)\le A\}}.
 \tag{9}
$$
Indeed (8) gives pointwise convergence almost everywhere, including at points of zero curvature; for each regular $p$ at most one finite $s$ is an equality threshold. The integrals of the two sides converge to the same value $(A/c_d)^{2/(d+1)}\Omega(K)$ by the floating body theorem and direct integration in $s$, respectively. Apply the nonnegative form of Scheffé's lemma. This step prevents loss of mass at shrinking exceptional boundary patches or arbitrarily large rescaled depths.

## 3. The limiting insertion array

In a rescaled body the Poisson intensity and the volume-change multiplier are both one, with insertion at zero. For each $p,s$ above, the two insertion vectors in (4) converge in moments to the corresponding local insertions in (7). We specify the local definition and bounds to justify this even though (7) is unbounded.

Intersect each domain with a centered box $[-R,R]^d$. For $R$ sufficiently large all domains have a common ball $B(0,b')$ about the insertion point, with $b'>0$ allowed to depend on $p,s$. In any such bounded truncation a visible cap containing zero has volume at least $c_{b'}$, and every such cap of volume $\le t$ is inside the ball of radius $C_{b'}t$ by coning from a smaller ball in the common half-ball to each point of the cap. Thus the union has volume $\le C_{b'} t^d$, which suffices at unit intensity. For visible facets with cap volumes in $(t/2,t]$, the $l$-th moment of their number on full-dimensional samples is at most
$$
 C_{b',l} e^{-t/2}\sum_{i=1}^{dl} (C_{b'}t^d)^i .
$$
Indeed for any ordered $l$-tuple of defining sets all distinct defining points must lie in the indicated union and the remaining Poisson sample must avoid the first open cap. This follows by the factorial insertion identity as in F §3. Sum over dyadic scales from $c_{b'}$ with score bound $C(1+t)$ per facet. For a count at most $d$, use the bound by $C(1+\text{domain volume})$ times the Poisson lower-tail estimate for moment control. We obtain uniform boundedness of every fixed moment in these charts.

As in F (10), under nested-box coupling the probability of a change in the insertion vectors on extending the box of radius $R$ to *any specified larger box* is at most $C_{b'} R^C e^{-c_{b'}R}$. This part of F uses only convexity and the common inner ball, not the number of facets. To recall, if the domain reaches past the smaller box then its part inside has volume at least $c_{b'}R$ by coning. Unless the inside hull is lower dimensional, a change in the visible list requires an empty halfspace containing zero and reaching a domain point outside the box. The latter condition gives a test region of volume at least $c_{b'}R$ with slack bounded away from zero, by taking combinations of a point at distance $R/2$ on that segment with a smaller ball on the positive side of the central plane. A normal net of mesh $c/R$ and a threshold grid of small constant mesh detect it using polynomially many empty-set tests. The visible list determines the changes and incident counts by F §1. The exponential estimate gives stabilization along integer radii and uniform $L^2$ truncation error tending to zero by the higher moments just established.

For fixed box size the local inputs can be coupled with disagreement probability tending to zero by (7), using the same common and private Poisson processes on the union. Thus (4)'s integrand converges pointwise at the indicated $p,s$ to the corresponding stabilized array in (7), with expectations and the $u$-integration justified by the moment bounds. No face count or volume of an entire infinite hull is needed.

When $\kappa(p)>0$ set $\lambda=\kappa(p)^{-1/(d+1)}$. The transformation $(z,h)\mapsto(\sqrt\lambda L_p^{1/2}z,\lambda h)$ has determinant one and sends (7) to
$$
 \{(z,h): h\ge |z|^2/2 - t\},\qquad t=\lambda s a_p .
$$
The stabilized scores are invariant under such a transformation, by taking the finite-domain images of boxes and using the same truncation estimate (the images contain centered boxes of radius tending to infinity). Write $G(t)$ for the universal unit-intensity insertion array of this last domain.

Apply (9) to the band $b<nv\le A$ by subtracting two thresholds. By the last bound of (5), the change of variables (6) and the pointwise limit, the integral over this band of $n^{1-\alpha} G_n(x)\,dx$ converges to
$$
 \int_{\{\kappa>0\}}\int_{\{b<V(p,s)\le A\}}
 a_p G(\kappa(p)^{-1/(d+1)} s a_p)\,ds\,dS(p)
 = \Omega(K)\int_{\{b<c_d t^{(d+1)/2}\le A\}}G(t)\,dt.
$$
For clarity one may extend the bounded integrands by zero outside the band, replace the band weights by their $L^1$ limits, then use dominated convergence. The other two bounds of (5) make the tails negligible as $b\downarrow0$ and $A\uparrow\infty$. Absolute integrability of the universal array follows by this same argument for a ball, taking absolute values componentwise. Therefore (1) holds for the Poisson model with $(b_d,\Gamma_d)=\int_0^\infty G(t)\,dt$.

Every matrix diagonal entry is positive by the lower bounds of [Bárány–Reitzner, Theorem 2.1](https://www.renyi.hu/~barany/cikkek/121.pdf#page=4) applied to a ball, with the floating-body theorem. The first vector entry is positive, for instance because in the universal domain there is positive probability of an empty horizontal lower cap at the insertion point, and on that event the point is outside every truncated old hull. The vertex coordinate has the same mean by (4). Every other expected face coordinate is bounded below by a positive dimensional multiple of the expected vertex count up to exponentially small errors: on a full-dimensional simplicial hull each vertex is on at least one $i$-face and each such face has $i+1$ vertices.

## 4. Passing to fixed sample size

We use the approximations of U (14)–(21) simultaneously on the fixed vector of coordinates. Explicitly, there are statistics $X_n^0,H_n$ depending only on the restriction to $W(\tau)$, $\tau=C_0\log(m)/n$, such that
$$
 \|X_n-X_n^0\|_2=O(m^{-2})\quad\text{in both models},\qquad
 \|X_n-H_n\|_{2,\rm Pois}=o(\sqrt m).
$$
These are the truncated facet scores and their conditional expectation integrating out the shallow points, with the same Poisson-based deterministic functions evaluated in both models. Also
$$
 \|\operatorname{Cov}_{\rm Pois}(H_n)\|=O(m),\qquad
 \mathbb E_{\rm Pois}|H_n-\mathbb E_{\rm Pois}H_n|^4=O(m^2)
$$
from U (16)–(20) coordinatewise. Here $m\to\infty$ by the classical wet-part lower bound, U (2). The restriction has volume $p=w(\tau)=o(1)$. Its binomial likelihood ratio $D$ against Poisson is bounded above by $1+O(p+1/n)$ and has $\mathbb E_{\rm Pois}(D-1)^2=O(p+1/n)$ by Stirling at the Poisson mode, U §7. Thus $\|X_n^0-H_n\|_2=o(\sqrt m)$ transfers to the binomial model and hence so does the approximation of $X_n$ by $H_n$. Cauchy–Schwarz and the fourth moment bound show that the first and second moments of $(H_n-\mathbb E_{\rm Pois}H_n)/\sqrt m$ differ by $o(1)$ between the models. Undoing the approximation changes the means by $o(\sqrt m)$ and covariances by $o(m)$. Since $m=O(n^\alpha)$ this proves (1) with the very same constants also in the binomial model.

## 5. Differences of every fixed order

We justify passing from asymptotics of the counts to their differences; in general, an asymptotic equivalent alone cannot be differenced. For each $i$ there is a finite nonnegative measure $\nu_i$ on $[0,1]$ such that
$$
 a_i(n)=A_i(n)+O(e^{-cn}),\qquad
 A_i(x)=\binom{x}{d}\int_{[0,1]} t^{x-d}\,d\nu_i(t)\quad (x>d).
 \tag{10}
$$
Use the origin chosen above. For an independent uniform $d$-tuple with vectors $y_1,\ldots,y_d$, take $t$ to be the mass of the halfspace on the origin's side of its plane, and weight by the expected number, over a uniform unit $c$, of subsets $I$ of size $i+1$ for which the expansion of $c$ in this basis has nonnegative coefficients off $I$. This bounded nonnegative weight defines $\nu_i$ by pushforward; ignore singular tuples. The other sample points all lie on that side with conditional probability $t^{n-d}$. As in F §6, when the origin is inside the hull the summed weights count each face once: on its dual face in the polar the maximizing vertex for $c$ is unique almost surely and corresponds to a containing facet, with the displayed sign criterion by the active inequalities there. The exceptional event has exponentially small probability by hitting small balls around an interior simplex enclosing the origin, and counts and weights have polynomial total bounds. This proves (10), without a polytope assumption on $K$.

For every fixed integer $r\ge0$ and large real $x$,
$$
 |A_i^{(r)}(x)|\le C_r x^{-r} A_i(x/2).
 \tag{11}
$$
Differentiate the polynomial prefactor and the integral, using $\sup_{0<t\le1} t^{x/2}|\log t|^j\le C_j x^{-j}$, and positivity. Also $A_i(x)\le C A_i(\lfloor x\rfloor)$ by comparing the integral to the earlier exponent.

If $\Omega(K)>0$, (1), (10), (11) give $A_i(x)\sim c_i(K)x^\alpha$ on the whole positive real tail, by interpolation over unit intervals. On $1/2\le s\le2$ the functions $n^{-\alpha}A_i(ns)$ converge uniformly to $c_i(K)s^\alpha$ and have bounded derivatives of every fixed order by (11). Hence all fixed derivatives converge on interior subintervals by Arzelà–Ascoli and the fundamental theorem of calculus. Apply
$$
 \Delta^l A_i(n)=\int_{[0,1]^l} A_i^{(l)}(n+t_1+\cdots+t_l)\,dt_1\cdots dt_l
 \tag{12}
$$
and use (10) to get (2).

For a polytope, F (1) gives $A_i(n)=P_i(\log n)+O(n^{-\eta})$ with $\deg P_i\le d-1$. Its leading coefficient $b_i(K)>0$ at degree $d-1$ follows from the classical leading face means, or from Efron's identity and the wet-part lower bound for vertices and then the incidence estimate in §3. Indeed a fixed point with $v(x)\le1/n$ is missed with probability bounded below by the probability its minimum cap contains no sample points; also $n w(1/n)\gtrsim(\log n)^{d-1}$. This first gives the vertex bound in the Poisson model by F (4), and F gives the same polynomial in both models.

Again (11) extends the expansion to real $x$, decreasing $\eta>0$ if necessary to absorb $O((1+\log x)^{d-1}/x)$. For
$R_n(s)=A_i(ns)-P_i(\log(ns))$
on $[1/2,2]$ this gives $\|R_n\|_\infty=O(n^{-\eta})$ and $\|R_n^{(l+1)}\|_\infty=O_l((1+\log n)^{d-1})$ by (11). On $[3/4,5/4]$ approximate $R_n^{(l)}$ by the $l$-th forward difference of step $h=n^{-\eta/(l+1)}$ divided by $h^l$. By the scaled version of (12) the error is $O_l(h(1+\log n)^{d-1})$ and the difference quotient itself is $O_l(h^{-l}n^{-\eta})$. Both are $o(1)$ even in $d=2$. The $l$-th derivative in $s$ of $P_i(\log n+\log s)$ has leading term
$$
 b_i(K)(d-1)(\log n)^{d-2}(-1)^{l-1}(l-1)!\,s^{-l},
$$
with lower powers only, by polynomial expansion. Substituting in (12), remembering the factor $n^{-l}$ for the conversion of derivatives, and applying (10) proves (3).

## Reviewed companion from the December campaign

PASS spatial white-noise R285 upgrade, include alternate scalar companion solely as technical proof (R551 scalar prior). Full lead: arbitrary convex K, bounded real Borel radial boundary tests, both Poisson/fixed size, covariance n^((d+3)/(d+1)) limit v_d∫gh dΩ and Gaussian finite-dimensional distributions incl zero-area degeneracy, no process tightness. Calka–Schreiber–Yukich ball radial Brownian sheet and Calka–Yukich smooth face variance prior. Reviewed localization dependency companion §§1–5: tangent inner/outer balls exhaust positive-curvature Alexandrov points, height/angle bounds, common-cap operator R191, visible facets dyadic exponential cutoff, weighted variance Poincaré and Scheffé wet radial measure; cube dependency CLT and nested fixed-count L2 coupling with count deviation and uniform wet t bound. Spatial proof uses cap union volume O(t), pair cov bound exponential depth+anchor distance, scaled Poisson local restriction coupling on compact boxes, lower-plane slope cutoff incl moving query not in good set, no-atom via finite-box joint continuous heights. Integrate both anchors with local Jacobians and L1 differentiation for Borel tests; unimodular paraboloid map gives curvature^(1/(d+1)) density. Bad area exhaustion via weighted variance; Cramér–Wold and nested coupling close finite-dimensional Gaussian. No new scalar volume CLT.  Second companion smooth joint manuscript (254 lines): independent audit of intrinsic-volume portions passes. Boundary density dist^beta beta>−1, C²+ K, variable continuous p, all intrinsic volumes+faces, common covariance rank d+floor(d/2), both models. Outer parallel volume Steiner transform, exact support-inequality supremum offsets, tangent Jacobian checked; positive fixed t penalty localizes; cap mass exponent D, moment truncations, near-label coupling intensity L1 even negative beta, error beta/Hölder; determinant sign approximation for face angles by conditional slab; covariance integral and tail exponential. Nondegeneracy offset switch guarded apex, Moreau envelope inclusion and bounded slope/shield, integrated variation via polar simplex cells exact polynomial in th with positive coefficients, Vandermonde separates all offsets while face counts remain constant. Poisson to binomial local likelihood and global L1 coupling verified (M/n small). HOWEVER face-count circuit rank and dependency-graph normal bound import the still unaudited block-beta variance manuscript (K0283 report explicitly held this file). Full smooth joint theorem and K1022 therefore remain conditional on checking block proof. Recommend attach spatial lead + alternate scalar technical companion only now; do not certify smooth joint full until block audit complete.  **Dependency closure update:** independently audited all of sylvester/random-polytope-block-variance.md, including §§2–3. Passed. Each cap has unit label mass via t window and direction balls, deterministic inner/outer product patches and deleted shell mass O(τ^b y/n); falling-factorial empty-inner-cap moments y^d exp(−cy); critical simplex profile integration scale M. Intersection resampling gives covariance bound occupancy^ρ times exponential moments; second-angle weight e^(α A), substitution integrates tails e^(-g max(A,B)), permitting trimming with positive χ and dominated convergence of covariances. Anisotropic coordinate changes yield exact product intensities and L1 convergence via slicing incl negative β, cap tuple thresholds stabilize a.e., finite-exponential Cramer signs stabilize even tied profile exponents, covariance local integral. Circuit switching guarded by strictly deeper surrounding projections; only supporting coplanarity at Radon circuit crossing, exact increment vectors triangular. Pack critical integer profiles with variable regions disjoint from all other buffers; conditional independent switches give rank lower bound, half-open fan symmetry upper. Trimmed cell dependency-degree control and interpolation identity (19) with third derivatives valid, binomial likelihood/occupancy transfer variance O(M²/n) and absolute coupling O(M/√n). This closes the smooth joint companion's imported face circuit/rank and CLT steps, so its full theorem is now independently supported (including rank d+floor(d/2) for limiting or conditioned full-dimensional hull, actual unconditioned finite-intensity rank 2d). Also K0283 fluctuation companion may be admitted separately scoped as upgrade of same project, no duplicate expectation close. K1022's reviewer should check that the *remaining* own-source proof is correct and links both dependencies. See [vu-random-polytope-affine-surface-area-white-noise](supporting/vu-random-polytope-affine-surface-area-white-noise.md); [vu-random-polytope-volume-clt-positive-affine-surface-area](supporting/vu-random-polytope-volume-clt-positive-affine-surface-area.md); [random-polytope-smooth-joint](supporting/random-polytope-smooth-joint.md).

## Reviewed companion from the December campaign

PASS R285 upgrade scoped. Main already all-boundary affine-area moments and positive-area adjacent differences; retain explicit zero-area little-o difference (not sign) and subanalytic companion's rational shared exponent/log degree and all fixed discrete difference signs. Lead audit: positive angle/section face expansion using BP and external-angle average; ellipsoid transformation via Haar internal rotation makes J ratio independent eccentricity, John domination by vertex angle. Alexandrov support Hessian full rank section ellipsoid limit and singular rank gives vanishing normalized density, no global curvature regularity. Schütt vertex expectation saturation Scheffé transfers L1 to all face weights; beta adjacency multiplier p−x and comparison n/2 exponential tail gives limit gamma times constant hence zero at Ω=0. Subanalytic proof: keep height, express positive semialgebraic angle integrals before integration, constructible cap mass Cluckers–Miller compared to largest inscribed simplex definable volume. Rectilinearization analytic monomials/units; bounded ratio after logarithm expansion forces cancellation of negative powers and constant log powers, yields uniform coordinate Hölder. Critical exponent factorization project face values, inclusion-exclusion differences gain integrable powers; log simplex integral and positive top coefficient, finite differences via discrete Leibniz and controlled exponential remainder, no differentiation of big-O. Common all-face exponent via angle domination+incidences, nonpolytope subanalytic continuum of exposed points supplies polynomially many uniformly hittable disjoint caps by definable gap power; polytopes log exponent d−1 prior and fixed differences sign. No eventual zero-area general nondefinable sign. Distinct from Aiger 2026 d3 all sample monotonicity and Devillers et al facet positive-power. See [random-polytope-fvector-arbitrary-boundary](supporting/random-polytope-fvector-arbitrary-boundary.md).

## Reviewed companion from the December campaign

# K1612 independent targeted audit UPGRADE R285, not independent. Lead's uniform-polytope all fixed differences coincide with R285 Theorem 2 equation (3); retain alternate conic angle/vacancy mixture proof only as dependency. Genuine extension is companion random-polytope-regularly-varying-face-monotonicity.md: arbitrary volume-AC sampling law with regularly varying expected f-vector gives normalized fixed differences falling-factorial α; bounded positive piecewise polynomial densities on polytopes yield full expansion and eventual strict monotonicity. Checked Gauss–Bonnet odd intrinsic-volume representation, independence and positive cap vacancy mixture, semialgebraic clipping/Gram-Schmidt constructible integrals and rational-power/log expansion beta estimates. Companion's positive moment mixture gives Montel bounds, real integer regular-variation sandwich and Cauchy derivatives, then FTC; density comparison anchor weights and caps preserve leading log degree. [Aiger 2026](https://arxiv.org/abs/2612.05819) is all sample counts in R³ uniform body; [Devillers et al. 2012](https://doi.org/10.1214/ECP.v18-2469) treats facets. Neither the general AC regularly varying implication nor piecewise polynomial polytope package located in targeted search. Attach both sources, narrow novelty to companion, no separate rank. See [random-polytope-interior-fvector-eventual-monotonicity](supporting/random-polytope-interior-fvector-eventual-monotonicity.md); [random-polytope-regularly-varying-face-monotonicity](supporting/random-polytope-regularly-varying-face-monotonicity.md).
