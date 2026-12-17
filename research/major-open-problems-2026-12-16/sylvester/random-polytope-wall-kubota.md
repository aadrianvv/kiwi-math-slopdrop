# Intrinsic volumes below surface area for random boundary polytopes

Use the notation of [the wall-fluctuations paper](random-polytope-wall-fluctuations.md): $K\subset\mathbb R^d$ is a full-dimensional convex polytope, $d\ge3$, and $Q_n$ is the hull of an independent sample on its boundary, of size $n$ or Poisson size of mean $n$. In this supplement assume that on each facet $H$ the sampling density $g_H$ in surface measure extends continuously to $H$ and is bounded above and bounded away from zero. The extensions need not agree between facets. In particular this includes uniform boundary sampling, with no simplicity assumption on $K$.

Let $V_k$ denote the intrinsic volumes normalized by Steiner's formula, so $V_d$ is volume and $2V_{d-1}$ surface area. Set
$$
 D_{n,k}=n^{1/(d-k)}(V_k(K)-V_k(Q_n)),\qquad 1\le k\le d-2.
$$
For an empty hull use zero intrinsic volumes.

**Theorem.** Simultaneously over these $k$, the variables $D_{n,k}$ converge jointly in distribution and in all polynomial moments to independent variables $D_k$ with the following description. Each $D_k$ is a sum of independent, nonnegative, finite-moment terms indexed by the **$(k-1)$-faces** of $K$. Each summand has unbounded support and is non-Gaussian. In particular
$$
 \mathbb E[V_k(K)-V_k(Q_n)]\sim n^{-1/(d-k)}\mathbb E D_k,\qquad
 \operatorname{Var} V_k(Q_n)\sim n^{-2/(d-k)}\operatorname{Var}D_k,
$$
with strictly positive, finite constants.

The convergence holds jointly, also in moments, with the centered Gaussian face-vector limit and scaled missing volume $Y$ from the wall-fluctuations paper. The face limit is independent of all these variables. $D_k$ for $k\ge2$ are independent of $Y$ jointly with $D_1$ (that is, the block $(D_k)_{2\le k\le d-2}$ is independent of $(D_1,Y)$). $D_1$ and $Y$ use the **same** corner processes; indeed $0<\operatorname{Corr}(D_1,Y)<1$. If $\mathbf W$ includes the Gaussian surface-area coordinate as in [the surface supplement](random-polytope-wall-surface.md), that whole Gaussian block is independent of these limits as well. We make no claim in this supplement concerning $V_{d-1}$.

[Reitzner–Sonnleitner (2025), after Remark 1.5](https://arxiv.org/html/2509.20058v1) discuss the unknown intrinsic volumes and distributional questions for the polytopal model. Results on bodies with positive curvature, or on samples from the interior of a polytope, do not supply these laws. This is a **boundary** extension of the architecture in [Kiwi R550, *Independent non-Gaussian limits for the lower intrinsic volumes of random hulls in a polytope*](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/random-convex-hulls/r550-random-hull-intrinsic-deficit/POLYTOPE.md), which treats positive density in the **interior** of $K$. That draft already uses Cauchy–Kubota projection, joint localization along affine faces, a lower envelope, and integrable barycentric estimates, with scale $n^{-1/(d-k+1)}$ for $k<d$. The distribution in our fiber is instead supported on the boundary of the normal-space cone. Losing one power changes the exponent and makes $k=d-1$ critical rather than part of these Poisson limits. The joint Gaussian-block independence and the coupling with the missing-volume law also need the boundary analysis.

## 1. Projection and the relevant face processes

Translate the body to have $0$ in its interior, and choose $\rho>0$ with $2\rho B^d\subset K$ where $B^d$ is the unit ball. Write $E$ for a $k$-dimensional linear subspace, $\pi_E$ for orthogonal projection, and $dE$ for Haar probability on the Grassmannian. Use
$$
 V_k(K)=c_{d,k}\int |\pi_E K|_k\,dE,\qquad
 c_{d,k}=\binom dk\frac{\kappa_d}{\kappa_k\kappa_{d-k}},
$$
where $\kappa_i$ is unit-ball volume. Fix $k$ and put $r=d-k\ge2$, $\varepsilon=n^{-1/r}$.

For almost every $E$, each facet of $\pi_E K$ is $\pi_E F$ for a unique $(k-1)$-face $F$ of $K$ exposed by its outer unit normal $\nu\in E$. Indeed, almost surely the restriction of projection to every face has rank the lesser of $k$ and its dimension, by general position and finiteness. Thus the exposed face at each projected facet has dimension exactly $k-1$. We only sum over such visible $F$ for a given $E$. Write $S_F=\operatorname{lin}(F-F)$ and
$$
 h=h_K(\nu)>0,\qquad E_0=E\cap\nu^\perp,\qquad
 J=|\det(\pi_{E_0}:S_F\to E_0)|.
$$
Use $J=1$ for $k=1$ and counting measure on vertices. For $y\in\operatorname{relint}F$, put $q=\pi_E y$, $w=\pi_{E_0} y$. On the event $\rho B^d\subset Q_n$ let $1-\delta_n(E,y)$ be the largest multiplier of $q$ lying in $\pi_E Q_n$; use $\delta_n=1$ on the complement, of exponentially small probability by the finite-neighborhood argument of §1 of the companion. Radial integration over the pyramids from the origin to projected facets gives, up to an error exponentially small in every fixed $L^p$,
$$
 D_{n,k}=c_{d,k}\int\sum_{F\text{ visible}}
  J h \int_F \frac{1-(1-\delta_n(E,y))^k}{k\varepsilon}
     \,d\mathcal H^{k-1}(y)\,dE. \tag{A}
$$

For each $F$ decompose a point $x$ uniquely as $x=u+\varepsilon z$, $u\in\operatorname{aff}F$, $z\in S_F^\perp$. In $S_F^\perp$ let $C_F$ be the pointed cone defined by the inward homogeneous inequalities of the walls $H\supset F$, and $C_{F,H}$ its facet lying parallel to $H$. For $x\in K$, always $z\in C_F$. For a visible $F$ the vector $\nu$ exposes exactly $F$, so
$$
  -\nu\cdot z\ge b(E,F)|z|\quad(z\in C_F)
  \qquad\text{with } b(E,F)>0.
$$
Indeed translating a relative interior point of $F$ a sufficiently small distance along a nonzero cone vector enters $K\setminus F$, and one uses compactness of the unit section.

Take independent Poisson processes $\Pi_F$, one for every face in these dimensions. On $F\times\partial C_F$ the intensity of $\Pi_F$ is
$$
 \sum_{H\supset F} g_H(u)\,d\mathcal H^{k-1}(u)\,d\mathcal H^r|_{C_{F,H}}(z).
 \tag{B}
$$
For $k=1$ this is precisely the vertex process of the companion. For visible $F$ and $y\in\operatorname{relint} F$, let $L_F(E,y)$ be the infimum of
$$
 \sum_i\alpha_i(-\nu\cdot z_i)
 \quad\text{over finite choices }(u_i,z_i)\in\Pi_F,\quad
 \alpha_i\ge0,\quad\sum_i\alpha_i=1,\quad
 \sum_i\alpha_i\pi_{E_0}u_i=w.
 \tag{C}
$$
We will prove this is finite almost surely at fixed $E,y$. All quantities here can be taken measurable: the finite linear programs on bounded tubes are measurable by compactness of the coefficient simplex (equivalently, test finite basic solutions), and the infimum is a countable limit. The limit variable is
$$
 D_k=c_{d,k}\sum_{\dim F=k-1}
 \int_{E:F\text{ visible}} J\int_F L_F(E,y)\,d\mathcal H^{k-1}(y)\,dE.
 \tag{D}
$$

## 2. Local convergence and the lower envelope

At each fixed $R<\infty$ the point configurations of $(u,z)$ with $|z|\le R$ converge jointly in total variation to the corresponding restrictions in (B). On incident walls this follows in the Poisson model by $L^1$ intensity convergence: the factor $n\varepsilon^r$ equals one and the indicators of membership in the transformed wall tend almost everywhere to those of $F\times C_{F,H}$. Indeed $\operatorname{aff}F\cap K=F$, nonincident inequalities are strict at relative interior points, and the $u$ variables stay bounded. Nonincident walls have negligible intensity. If the restriction to $\operatorname{aff}F$ of their affine equation is constant it is nonzero, making the tube eventually disjoint. Otherwise solve the equation for one tangent coordinate; the $r+1$ small normal coordinates cost $O(\varepsilon^{r+1})$ in surface measure.

Any two distinct tubes have overlap of intensity $o(1)$: in coordinates of the higher-dimensional face (either if tied), the limiting tangent location $u$ would have to belong to the other face as well, a set of zero tangent measure. This follows by the same bounded convergence, including when tube radii decay at different rates. Removing overlaps therefore gives independent process limits in total variation. For binomial sampling the same holds by Poisson approximation of the count in their union, of mass $O(1/n)$, with identical conditional location law.

Couple the sample processes to the single collection $(\Pi_F)$ so that for a deterministic sequence $R_n\uparrow\infty$ increasing sufficiently slowly all coordinates agree in their radius-$R_n$ tubes with probability tending to one. This follows by diagonalizing the fixed-$R$ total variation statements and disintegrating maximal couplings on standard Borel spaces. Along any subsequence one can take a further subsequence where agreement and interior-ball containment both hold eventually almost surely.

Fix generic $E$ and $y$ as above. For the actual points put $D_i=-\nu\cdot z_i$ and
$$
 B_i=\pi_{E_0}x_i+\varepsilon D_i w/h.
$$
Then $h\delta_n(E,y)/\varepsilon$ equals the minimum mean $D_i$ of a convex combination with mean $B_i=w$. In fact the normal coordinate of the combination forces the radial multiplier $1-\varepsilon\sum_i\alpha_iD_i/h$, and its tangential equation is precisely the constraint displayed. The largest multiplier is positive on the interior-ball event. All $B_i$ stay uniformly bounded, including for points outside any fixed tube, since $x_i\in K$, $h\ge2\rho$, and $\varepsilon D_i=h-\nu\cdot x_i$.

Almost surely there are finitely many process anchors in a bounded tube whose projected $u_i$ enclose a ball about $w$ in $E_0$: take small relative neighborhoods bracketing $y$ in $F$, each of infinite intensity on allowing all normal radii. For $k=1$ take one anchor. These anchors persist, with their $B_i$ still enclosing a fixed smaller ball, on the eventual-agreement subsequence. Let $A$ bound their heights $D_i$. In the dual linear program maximize $\ell(w)$ over affine functions $\ell$ on $E_0$ with $\ell(B_i)\le D_i$. The zero function is feasible; using only the anchors, every competitor with $\ell(w)\ge0$ has $\ell(w)\le A$ and slope bounded by $A$ divided by the smaller ball radius. This also covers dimension zero with slope zero. Therefore heights above a fixed finite threshold cannot bind, uniformly in $n$ along the subsequence. Since $D_i\ge b(E,F)|z_i|$, a single finite random radius suffices for both the actual minimum and (C). Here finite linear programming duality applies also to (C) by first truncating above the anchors and then increasing the cutoff, with the same bound on all relevant duals.

On this finite tube $B_i\to\pi_{E_0}u_i$. The optimum converges: dual optimizers are bounded, any limit is feasible, and a limiting optimal affine function can be shifted down by a vanishing constant to stay feasible for the perturbed constraints. This proves under the coupling, at each fixed admissible $E,y$,
$$
                 h\delta_n(E,y)/\varepsilon\longrightarrow L_F(E,y)
                 \quad\text{in probability}. \tag{E}
$$

## 3. Uniform control of approach to smaller faces

It is important not to divide here by a small singular value of the projection. Triangulate each $F$ into finitely many simplices. For $y$ in the relative interior of one simplex let $\lambda_1,\ldots,\lambda_k$ be its barycentric coordinates and define
$$
 m_y=\prod_{i\ne i_*}\lambda_i,\qquad
 \lambda_{i_*}=\max_i\lambda_i.
$$
Use $m_y=1$ for $k=1$. In the affine coordinates indexed by $i\ne i_*$, a box centered at $y$ with half-widths $\lambda_i/(2k)$ lies in the simplex: the last barycentric coordinate loses at most $1/(2k)$. Within the box choose $k$ disjoint smaller neighborhoods whose arbitrary representatives bracket $y$ in their convex hull and each of whose $(k-1)$-volumes is at least $c m_y$. This follows by scaling fixed neighborhoods of the vertices of a small simplex enclosing the center of the unit box; for a point use the singleton.

Choose one wall $H$ containing $F$, and choose $r$ additional points $v_j$ in $H$ which together with the simplex on $F$ span a $(d-1)$-simplex. For each neighborhood thicken it inside $H$ using points
$$
 (1-\textstyle\sum_j s_j)u+\sum_j s_j v_j,\qquad 0\le s_j\le t/(2r),
 \quad 0<t\le1,
$$
where $u$ lies in that neighborhood. This parametrization has Jacobian a fixed positive multiple of $(1-\sum_j s_j)^{k-1}$, so each thickening has sampling mass at least $c m_y t^r$. If each is occupied, the hull has a point within $C t$ of $y$ in **ambient** space: combine the samples with the coefficients bracketing $y$ for their unthickened locations. If the hull also contains $\rho B^d$, convexity gives $y/(1+Ct/\rho)\in Q_n$ by combining that point with a suitable point of the ball. Thus, with constants **independent of the projecting plane**, in either model
$$
 \Pr(\delta_n(E,y)>C' t)\le C e^{-c n m_y t^r},\qquad 0<t\le1.
$$
Take $C'\ge1$. Since $\delta_n\le1$, integration gives for every finite $p\ge1$
$$
 \|\delta_n(E,y)/\varepsilon\|_{L^p}\le C_p m_y^{-1/r}.
 \tag{F}
$$
This bound is integrable in $y$: the omitted coordinate is maximal and the other coordinates have exponents $-1/r>-1$. This is precisely where $k\le d-2$ is used (except that vertices need no such test).

By (E) and (F), the integrand in (A) converges in every $L^p$ to the one in (D) for almost every $E,y$, using a higher moment for uniform integrability. Minkowski's inequality and dominated convergence with (F) yield $D_{n,k}\to D_k$ in all finite $L^p$ under the coupling. Independence between distinct faces and levels follows from (B).

Every face is visible with $b(E,F)$ bounded below on a set of positive Haar measure: choose a unit vector $\nu$ exposing $F$ exactly and the plane $E=S_F\oplus\mathbb R\nu$. In a neighborhood the projection on $S_F$ stays nonsingular and the unit generator of $E\cap S_F^\perp$ near $\nu$ remains in the relative interior of the normal cone. On a smaller neighborhood $J$ is bounded below as well. If the radius-$R$ tube in $\Pi_F$ has no points, an event of positive probability for every $R$, then $L_F(E,y)\ge b(E,F)R$ there. Hence the summand in (D) has unbounded support and is non-Gaussian, as is the sum. In fact for $t\ge1$ we have
$
 e^{-C t^{d-k}}\le \Pr(D_k>t)\le C e^{-c t^{d-k}}.
$
The lower bound uses that the tube intensity in (B) is a constant times $R^r$. For the upper bound integrate the tail in §3 to take $C_p\le C p^{1/r}$ in (F), by the gamma integral. Minkowski in (D) and (E) gives the same order for $\|D_k\|_p$; Markov with $p$ a sufficiently small fixed multiple of $t^r$ for large $t$ gives the claim.

## 4. Joining with the face vector and missing volume

Here we use the results and notation of §§2,3,5,6 of the companion. For fixed $R,T$ replace (C) by the minimum for $|z|\le R$ truncated above at $T$ (an infeasible program gives $T$). Formula (D) then gives a bounded functional of the fixed tubes. Letting $R\to\infty$ at fixed $T$, and then $T\to\infty$, these bounded proxies tend to (D) in all $L^p$: first by the finite-radius argument of §2 here and bounded convergence, then by domination by $D_k$. The same proxies formed from the actual tubes, using the *limiting* program (C) with their coordinates, coincide with the corresponding limiting proxies with probability tending to one under the coupling. They therefore approximate $D_{n,k}$ in the same iterated $L^p$ limit, with $\limsup_{n\to\infty}$ innermost. The scaled missing volume can simultaneously be approximated by the fixed-radius variable of (20)–(21) of the companion. In particular its vertex processes are not resampled independently of $D_1$.

The union of all fixed tubes has sampling mass $O_R(1/n)$. Its intersection with any typical fixed-parameter patch of §3 of the companion has intensity tending to zero. For vertex tubes this is the terminal-coordinate argument at the end of §6 there. For positive-dimensional faces the patch shrinks to a vertex, which has zero tangential measure under (B); apply bounded convergence as in §2 here. Consequently the independent-copy replacement for all Poisson face scores in the last paragraph of the companion works unchanged for this larger union: the score differences have mean zero, vanishing second moment at fixed bulk parameters, and covariance dominated by (10) on the doubled process, giving $o(1)$ in $L^2$ for the change in the centered, normalized vector. This gives independence in the limit from all bounded proxies together. For fixed sample size, (19) transfers all products of centered score moments with the bounded local factors; the joint law of a Gaussian vector and a bounded vector is moment-determinate. Finally remove the proxies using the iterated bounds above and Hölder's inequality. This proves the claimed joint convergence and moment convergence.

The joint Gaussian assertion including surface area follows by exactly the same approximation and §3 of [the surface supplement](random-polytope-wall-surface.md), whose local-data criterion (4) was verified above.

## 5. The vertex variables are strictly correlated, but not perfectly

Fix a vertex and write $A$ for its summand of $D_1$, $B$ for its summand of $Y$. Both are nonnegative, square-integrable and decreasing functions of the same Poisson configuration on the boundary of its pointed tangent cone $C$. Here $B$ is the volume of the union of open empty caps $\{\ell(x)<1\}\cap C$ with $\ell$ positive on all extreme rays, by (20) in the flag theorem. Denote by $M$ the distance to the nearest point of this process. Formula (C) in dimension one shows $A\le C_0 M$, by testing this same point in every direction.

Condition on the process $\xi$ in the ball of radius $\eta<1$ and put $a(\xi)=\mathbb E[A\mid\xi]$, $b(\xi)=\mathbb E[B\mid\xi]$. The conditional covariance is nonnegative by positive association of the exterior Poisson process. For completeness, condition there on finitely many counts in disjoint bounded cells. Each conditional mean is decreasing in those independent counts by coupling iid positions in each cell, so their covariance is nonnegative by the one-variable independent-copy inequality and induction on the number of counts. Refine the cell partitions on increasing bounded domains so their counts generate the process, and pass to the limit by $L^2$ martingale convergence.

At $\xi=\varnothing$, $a_0=a(\varnothing)\ge\mathbb E A>0$ and $b_0=b(\varnothing)\ge\mathbb E B>0$ by monotonicity. For nonempty $\xi$, $a(\xi)\le C_0\eta$. We also have $b(\xi)\to0$ uniformly on nonempty configurations as $\eta\downarrow0$. Indeed couple to one exterior process beyond radius one and discard all points between $\eta$ and one. The resulting caps are contained in the union for this last exterior process alone, whose volume has finite expectation by conditioning the original process on an empty unit ball. For $x\in\operatorname{int} C$ with $\operatorname{dist}(x,\partial C)>2\eta$, any functional nonnegative on $C$ with $\ell(x)<1$ satisfies $\|\ell\|\le1/(2\eta)$ by applying it on the radius-$2\eta$ ball at $x$. Hence a point of $\xi$ prevents this cap being empty. The surviving volume is therefore bounded above by the volume of the exterior-only union within $2\eta$ of $\partial C$, tending to zero in expectation by dominated convergence.

Choose $\eta$ small so that $p=\Pr(\xi=\varnothing)\ge1/2$ and $a(\xi)\le a_0/4$, $b(\xi)\le b_0/4$ whenever $\xi\ne\varnothing$. Then
$$
 \operatorname{Cov}(A,B)\ge\operatorname{Cov}(a,b)
 \ge a_0 b_0\left[p-\big(p+(1-p)/4\big)^2\right]>0.
$$
On the other hand, on the positive-probability event $R<M\le R+1$ we have $A\le C_0(R+1)$ but $B\ge c R^d$, by placing a dilate of any fixed bounded positive cap inside the empty ball. Since $R$ can be arbitrarily large, no affine dependence is possible. The vertex pairs are mutually independent, so covariance matrices add, proving $0<\operatorname{Corr}(D_1,Y)<1$.
