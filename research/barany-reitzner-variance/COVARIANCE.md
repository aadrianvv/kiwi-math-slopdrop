# Covariances of intrinsic volumes and face counts of random polytopes

Research draft. Proposed proofs, pending independent review.

## Results and scope

Let $d\ge2$, $k=d-1$, $q=\lfloor d/2\rfloor$, and let $K\subset\mathbb R^d$ be a convex body of volume one. Let $P$ be the convex hull of either a homogeneous Poisson process of intensity $n$ on $K$ or $n$ independent uniform sample points in $K$. Write $N$ for the number sampled. Use the ordinary intrinsic volumes $V_j$ (so $V_d$ is volume) and the numbers $f_i$ of nonempty $i$-faces; count the whole polytope when it has dimension $i$. Put $V_j(P)=f_i(P)=0$ for an empty hull. Define
$$
 \rho=n^{-1/(d+1)},\qquad M=\rho^{-k},\qquad
 X=\big((n[V_j(K)-V_j(P)])_{j=1}^d,\ (f_i(P))_{i=0}^{d-1}\big).
$$
A subscript $*$ means retain only $f_0,\ldots,f_{q-1}$ in the face block.

**Theorem 1 (fixed smooth body).** Suppose $\partial K$ is $C^2$ with strictly positive Gaussian curvature. There is a fixed matrix $\Gamma_K$ such that in both models
$$
 M^{-1}\operatorname{Cov}(X)\longrightarrow\Gamma_K,\qquad
 M^{-1/2}(X-\mathbb E X)\ \xrightarrow{\rm law}\ N(0,\Gamma_K).
 \tag{1}
$$
The principal submatrix on the retained coordinates is positive definite, and
$$
 \operatorname{rank}\Gamma_K=d+q .
$$
Every diagonal entry is positive. In particular the correlations of the intrinsic volumes and face counts have limits, with the signs for volumes changed back if the volumes rather than their deficits are used. The same rank holds for their limiting correlation matrix. A local integral for $\Gamma_K$ is given in (15) below. There are $c,C,\alpha>0$ depending only on $K,d$ such that, for $2\le R\le c/\rho$ and sufficiently large $n$,
$$
 \big\|M^{-1}\operatorname{Cov}(X)-\Gamma_K\big\|
 \le C e^{-c R^{d+1}} + C R^{C}\big(\omega(CR\rho)+\rho^\alpha\big),
 \tag{2}
$$
where $\omega$ is a modulus of continuity of the Hessian of the homogeneous support function on $1/2\le |u|\le 2$. The same bound with adjusted constants holds for convergence of the correlations. This gives a power rate if the boundary is $C^{2,\beta}$ with $0<\beta\le1$.

**Finite versus limiting rank.** In the binomial model for sufficiently large $n$, and in the Poisson model conditioned on $N\ge d+1$ for *every* intensity $n>0$, the rank is $d+q$ even for arbitrary convex bodies. With the above face convention, the **unconditioned** Poisson covariance (and correlation) has rank $2d$ at every $n>0$. This distinction is exponentially small at the scale of (1), but matters to the literal finite-intensity question.

**Theorem 2 (arbitrary bodies; only volume and faces).** Write $W(t)$ for the set of points of $K$ belonging to a cap of volume at most $t$, and $m=n|W(1/n)|$. Put
$$
 Y=(n[1-|P|], f_0(P),\ldots,f_{q-1}(P)).
$$
In either model, uniformly over all $K$, even $K=K_n$, for $n$ sufficiently large depending only on $d$,
$$
 c_d m I\ \preceq\ \Sigma_Y:=\operatorname{Cov}(Y)\ \preceq\ C_d m I,\qquad
 \Sigma_Y^{-1/2}(Y-\mathbb EY)\ \xrightarrow{\rm law}\ N(0,I).
 \tag{3}
$$
The convergence holds along every sequence of bodies, with Kolmogorov error $O_d(m^{-c'_d})$ on every unit projection, uniformly over those projections. No smoothness-free covariance *limit* or similar statement for lower intrinsic volumes is asserted.

The motivating questions are the **Open Problems** following Theorem 3 in [Jens Grygierek, *Multivariate Normal Approximation for Functionals of Random Polytopes*](https://d-nb.info/120953147X/34#page=4) ([journal](https://doi.org/10.1007/s10959-020-00985-3), [preprint, after Theorem 1.4](https://arxiv.org/pdf/1904.00881#page=4)). That theorem approximates the vector in the smooth Poisson case by a Gaussian whose covariance still depends on intensity. We determine convergence and rank, distinguishing the convention on rare non-full-dimensional hulls. Volume normalization does not restrict the questions about correlations: a homothety and replacing intensity by the mean count suffice. We use the paraboloid scaling familiar from [Calka–Schreiber–Yukich](https://arxiv.org/abs/0912.4339) and [Calka–Yukich](https://arxiv.org/abs/1206.4975); the latter already established face-number variance asymptotics in smooth bodies. See also [Schulte–Trapp](https://arxiv.org/abs/2212.11896) for lower bounds and nondegeneracy results for other vectors including $L^p$ surface areas. Our mechanism uses projection probes jointly with face scores. Nondegeneracy is proved separately by varying a local pyramid and making elementary flips.

Sections 1–6 give the smooth result and finite ranks. Section 7 uses the estimates of the companion [*Uniform central limit theorems for random polytopes in arbitrary convex bodies*](UNIFORM-CLT.md) for (3). The independent geometric lower bound there does not require those normal approximation estimates.

## 1. Face coordinates and local changes

For a full-dimensional simplicial hull the Dehn–Sommerville identities make all the face counts fixed affine functions of $f_0,\ldots,f_{q-1}$. Indeed the coefficients $h_i$ of
$$
 \sum_{r=0}^d f_{r-1} (z-1)^{d-r}=\sum_{i=0}^d h_i z^{d-i},\qquad f_{-1}=1,
$$
satisfy $h_i=h_{d-i}$, and the transformation is triangular with unit diagonal. Thus the rank permitted by these identities is at most $d+q$. General position gives such hulls almost surely for $N\ge d+1$.

Here is a local construction used several times. In affine coordinates $(x,s)\in\mathbb R^k\times\mathbb R$ take $d$ anchor points close to the vertices of a fixed $k$-simplex $B_0$ in $s=0$, centered at the origin. Their convex hull $B$ is a graph over a simplex containing a fixed disk about zero in its relative interior after projection. In an open cylinder $U$ given by $|x|<a$, $0<s<b$ with $a,b$ sufficiently small, take $d+1$ free points. For a fixed anchor tolerance $\eta$ we will actually sample in $U_\eta=\{|x|<a,\ \eta<s<b\}$, with anchor displacements at most $\eta/C$ for a sufficiently large fixed $C$, so all free points are above $B$.

Assume the other sample points are below the anchor plane and all segments from them to free points pass through the relative interior of $B$. With $Q$ the hull without the free points and $T$ the hull of the anchors and free points, the new hull is $Q\cup T$, and $Q\cap T=B$. In fact every segment joining an outside sample point $y$ to a free point $z$ crosses the plane there. For arbitrary convex combinations on the two sides, their crossing is a convex combination of those crossings and anchor points: in signed height coordinates one can match the total positive and negative height in pairs and keep height-zero terms. If there is positive crossing height to match, it lies in the relative interior of $B$. This also proves convexity of the union. We require at least one outside point, so $B$ is a facet of both pieces. For generic configurations no other facets merge across the base. Thus each intrinsic-volume increment is $V_j(T)-V_j(B)$ by valuation, and changes of the free configuration change the face vector by the difference of the face vectors of $T$. Indeed all facets except the two copies of $B$ survive, all its proper subfaces are shared, and there are no other shared faces. Statements on generic configurations suffice throughout, as the point laws have densities.

There are local changes among the free points spanning the retained face coordinates. Fix $1\le l\le q$. Place their $d+1$ labels in a horizontal plane in $U$ so that any $d$ are affinely independent there and their unique affine dependence has positive and negative sets $A,D$ of sizes $l,d+1-l$. For example take centered simplices on complementary linear spaces of dimensions $l-1,d-l$, scale and translate the union. Their barycenters agree, and the dependence has full support. There is an open set of such configurations in the plane. Choose a generic one so there are no other coplanar $(d+1)$-tuples with the anchors: each mixed determinant is nonzero for generic choices, by freely varying the horizontal positions in the upper plane while the chosen anchors are affinely independent in the lower plane.

Perturb one free height a small amount in either direction. Exactly the upper simplices change: in one case their vertex sets omit one member of $A$, in the other one member of $D$. To see this, take the signed dependence of the horizontal projections. The signed height difference from the plane through the other $d$ free points at label $r$ equals the total dependence-weighted height divided by the coefficient at $r$. The anchors are strictly below all these planes for small perturbations. No other supporting tests change sign. No common mixed facet contains all of $A$ or all of $D$: at the flat position a supporting functional with equality on one set must have equality on both by the dependence, so it is the horizontal top plane. Consequently all face counts below dimension $l-1$ agree and the two values of $f_{l-1}$ differ by exactly one, since $|D|>l$. The $q$ difference vectors are triangular on retained coordinates. In addition the single-apex pyramid, with the other $d$ free points strictly inside it, changes every face count relative to the hull below $B$ (the new apex cones over the proper subfaces of $B$ and replaces its facet).

## 2. Intrinsic-volume increments in a flat chart

For $D_\rho(x,s)=(\rho x,\rho^2s)$ consider
$$
 I_j^\rho(T,B)=\rho^{-(d+1)}
       \left[V_j(D_\rho T)-V_j(D_\rho B)\right].
$$
For anchors tending to $B_0$ and free points in $U$ tending to a configuration in $U$, these increments have finite continuous limits in the configurations as $\rho\downarrow0$ and are uniformly bounded. The same argument gives a uniform bound for free points anywhere in the closure, as long as their horizontal positions are in the stipulated interior disk. For $j=d$ this is just volume. For $j<d$, apply Kubota's projection formula with a constant $b_{d,j}>0$ times Haar probability on the Grassmannian. For a uniform $j$-plane let $L$ be its horizontal $(j-1)$-plane and write its remaining unit vector with positive last component as
$$
 (r e,\sqrt{1-r^2}),\qquad e\in L^\perp\cap\mathbb R^k,\quad 0<r<1.
$$
The flag $(L,e)$ has the rotation-invariant probability and is independent of $r$, which has density proportional to $r^{d-j-1}(1-r^2)^{j/2-1}$ (the squared length of the projection of the vertical onto a uniform orthogonal complement has the beta law by the spherical Gaussian representation). With $r=\rho t$ the projection in rescaled coordinates is
$$
 (x,s)\longmapsto
 \left(\pi_L x,\ t\,e\cdot x+\sqrt{1-\rho^2 t^2}\,s\right).
$$
The projected volume factor $\rho^{j-1}\rho^2$ and density factor $\rho^{d-j}$ cancel the normalization. For $t$ larger than a fixed constant the projected difference is identically zero. Indeed write the base as $s=\ell(x)$ with bounded affine coefficients. To match a free point, move its horizontal projection in direction $e$ by
$$
 \frac{\sqrt{1-\rho^2 t^2}\,[s-\ell(x)]}
 {t+\sqrt{1-\rho^2t^2}\,\nabla\ell\cdot e}.
$$
This stays inside the projected base simplex in horizontal coordinates, and gives precisely its image. Thus only bounded $t$ matter and ordinary continuity of projected volumes and dominated convergence prove the assertion.

For a single apex at $(0,\lambda)$, $0<\lambda<b$, with the other free points strictly inside its pyramid, the limits are
$$
 I_j^0=c_j\lambda^{d-j+1},\qquad c_j>0,\quad 1\le j\le d .
 \tag{4}
$$
Indeed in the limiting integral change $t$ to $\lambda t$, so the last coordinate is multiplied by $\lambda$ and the integration weight contributes $\lambda^{d-j}$. At $t=0$ the image of the base has zero $j$-volume, whereas the apex over the projected base gives positive $j$-volume. This persists on an interval. The volume case is immediate.

It follows that with $d+1$ independent uniform free points in $U_\eta$, the conditional covariance, given the anchors, of
$$
 (I_1^\rho,\ldots,I_d^\rho,\ f_0(T),\ldots,f_{q-1}(T))
 \tag{5}
$$
is bounded below by a positive constant times the identity for all sufficiently small fixed $\eta$, anchor displacements $\le\eta/C$ and sufficiently small $\rho$. Otherwise take $\eta\to0$, anchors tending to $B_0$, $\rho\to0$ and unit coefficients with variance tending to zero. Couple the free points by rescaling their vertical intervals. At almost every limiting configuration all $(d+1)$-tuples are affinely independent, so face counts are locally constant. The bounded convergence just proved and compactness give a unit linear combination constant almost surely on $U^{d+1}$. It is therefore constant at every general-position configuration by continuity there. The pyramid tests (4) with the $d$ other points generic inside the pyramid force all intrinsic-volume coefficients to vanish, since all positive powers $1,\ldots,d$ occur and the face vector stays fixed. The triangular changes of §1 force the other coefficients to vanish. This is impossible. The same reasoning for volume alone and the face coordinates needs no flat scaling, and permits any volume multiplier in a fixed compact subinterval of $(0,\infty)$. We can also add any single face count instead of the retained face block and obtain its own positive variance: the $l=1$ flip replaces one simplex by its stellar subdivision at an interior point, adding faces in each dimension (at the top, $d$ facets replace one).

## 3. Independent local variations

We record the elementary probability step carefully since empty regions used for different local tests need not be disjoint. Suppose a collection of closed exclusion caps $E_a$ have volume $O(1/n)$ each. Inside each are $d$ small anchor neighborhoods and the free region from §1, all disjoint, each of volume comparable to $1/n$. Call these sets the boxes. Require that the boxes at $a$ avoid every $E_{a'}$ with $a'\ne a$. Require also that outside $E_a$, every point of $K$ satisfies the segment condition of §1 in its chart, for all choices in the boxes.

Call a test active if there is one sample point in each anchor neighborhood, precisely $d+1$ in the free region, and no other point in $E_a$. Additionally impose $N\ge 2d+2$ so there is an outside point. Each test has probability bounded below for large $n$, by the multinomial formula or independence of Poisson counts and the exponentially small lower tail of the total count. Expose $N$, memberships of all labeled sample points in every box and every cap, and then all locations except the free points of active tests. Conditional on these data the unexposed points are independent uniform in their respective free regions, since memberships in other caps do not refine those regions. As one active group varies, its change in the statistics is exactly its local change by §1, irrespective of all other groups. It follows by varying one group at a time that the vector is a fixed vector plus a sum of independent local terms, conditionally almost surely. By total variance the expected sum of these conditional covariance matrices is a lower bound for the full covariance.

For a fixed smooth body, place the origin of ambient space in its interior, let $h$ be the homogeneous support function, $p(u)=\nabla h(u)$ for unit $u$, and $Q(u)=\nabla^2 h(u)|_{u^\perp}$. The latter has eigenvalues between positive constants: it is the differential of the inverse Gauss map in tangent directions. We use constants depending only on $K,d$ through §6. Uniform inner and outer tangent balls hold at each $p(u)$, with radii $r_0,r_1>0$ respectively. For instance the gap $h(v)-p(u)\cdot v$ is bounded above and below by positive multiples of $1-u\cdot v$, by second-order Taylor expansion near $u$ and strict positivity off the diagonal. These inequalities of support functions give the balls centered at $p(u)-r_i u$. In particular a cap of height $a$ at $u$ has volume comparable to $a^{(d+1)/2}$ for small $a$, and lies in a ball of radius $C\sqrt a$ about $p(u)$.

Use as origin for the boxes $p(u)-A\rho^2u$, with outward axis $u$, and apply $D_\rho$ to their coordinates. Taking $A$ a sufficiently large fixed constant puts all boxes inside $K$ by the inner ball. Use as exclusion cap the cap of height $(A+1)\rho^2$ at $u$. In the local coordinates every outside point $(x,s)$ has $s<-1$ and $|x|\le C\sqrt{A-s}\le C'|s|$ by the outer ball. This ensures the segment condition by taking $a,b$ in §1 small: the intersection with the horizontal plane of a segment to $(x',s')\in U$ has horizontal norm at most $a+C'b$. Perturbing the anchors by at most $\eta/C$ preserves the condition uniformly. Indeed at an outside point the negative signed height relative to the perturbed graph is comparable to $|s|$, and at a free point the positive signed height is at most $b+O(\eta)$. Take $A$ first based on a fixed size for the anchors and an upper bound of one on $a,b$, then take $a,b$, then $\eta$.

Choose $\asymp M$ disjoint such caps by a maximal system of normals separated by $C''\rho$, with a sufficiently large constant. This works since $|p(u)-p(v)|\gtrsim|u-v|$ by the two lower support-gap bounds, and spherical balls of radius $\rho$ have area comparable to $\rho^k$. Each chart has Jacobian $\rho^{d+1}=1/n$. By (5) and the probability step,
$$
 \operatorname{Cov}(X_*)\succeq c M I,\qquad
 \operatorname{Var}(f_i(P))\ge c M\quad(0\le i<d)
 \tag{6}
$$
in both models. The sign change from increments to deficits has no effect on the matrix lower bound.

For the *finite rank* statements no smoothness is required. Any fixed body contains an open ball. Homothetic copies of a fixed full-dimensional simplex of a continuum of scales can be placed there, with all further sample points strictly in the interior. Every neighborhood of each such configuration has positive probability conditional on any fixed $N\ge d+1$. Thus a linear relation constant almost surely must be constant on these configurations, by continuity of the intrinsic volumes and local constancy of face counts there. Comparing the distinct homogeneities $1,\ldots,d$ forces all intrinsic-volume coefficients to vanish. For fixed $N\ge 2d+2$, the circuit tests in §1 fit inside the same ball after rescaling: take anchors, the indicated upper configuration, one point directly below the origin so the segment condition holds, and all remaining points strictly inside the lower pyramid. Choose the latter sufficiently close to the central lower point for the segment condition, with generic small perturbations. Their open neighborhoods show by the triangular differences that the retained face coordinates have no linear relation constant almost surely. Together with Dehn–Sommerville this proves the binomial and full-dimensional conditional Poisson rank statements. For unconditioned Poisson sampling, the empty configuration forces the remaining constant for the face relation to be zero. The configurations $N=1,\ldots,d$ have positive probabilities at every intensity, and give simplex face vectors triangular with last nonzero entry $f_{N-1}=1$. They eliminate all face coefficients. In (1), the event $N\le d$ contributes exponentially little: these exceptions to the affine relations are bounded in the face block and have probability $e^{-n}\sum_{l=0}^{d}n^l/l!$.

## 4. Local scores for the smooth model

Let $du$ denote ordinary surface area on $S^{d-1}$. We represent the statistics by
$$
 X=M\int_{S^{d-1}}\xi_n(u)\,du+\mathcal E_n,
 \qquad \|\mathcal E_n\|_{L^p}=O_{K,d,p}(e^{-c_p n})
 \tag{7}
$$
for any fixed finite moment order $p\ge1$, in either model. In moment bounds constants can depend on the order.

### Projection scores

For $1\le j\le d$, let $L$ be a Haar uniform $(j-1)$-plane of $u^\perp$, with probability $dL$, and $E=\mathbb Ru+L$. Put
$$
 \xi_{n,j}(u)=b_{d,j}\frac{|S^{j-1}|}{|S^{d-1}|}
 \int \int_0^{r/\rho^2}
 {\bf1}\{\pi_E(p(u)-\rho^2 t u)\notin\pi_E P\}
 \det(Q(u)|_L-\rho^2 t I_L)\,dt\,dL.
 \tag{8}
$$
Here restriction means compression, the empty determinant is one, $b_{d,d}=1$, and take $r$ sufficiently small relative to $r_0$ and the inradius about zero. Indeed $\pi_E K$ has support function $h|_E$, with boundary point $\pi_E p(u)$ and radius matrix $Q(u)|_L$. Its inner normal tube at distance $<r$ is parametrized by these points minus $s u$, $0\le s<r$, with Jacobian $\det(Q(u)|_L-sI_L)$. The projected inner ball of radius $r_0$ gives uniqueness of the nearest boundary point for these parameters, and every point in the tube has such a nearest point. For $j=1$ these are the intervals at the two endpoints. A fixed finite net of directions and the cap volume lower bound show
$\sup_v(h(v)-h_P(v))<r$ except with exponentially small probability (hit small fixed caps and use the uniform Lipschitz bounds for support functions). On this event $0\in\operatorname{int}P$ and no projection has a missing point outside the tube, by separation. Integrate by Kubota, disintegrate the invariant pair $(E,u\in S(E))$ in the other order, and use $n\rho^2=M$. This proves (7) for these components.

### Face scores

For each unordered $d$-tuple with linearly independent position vectors $y_1,\ldots,y_d$, take its hyperplane and outward unit normal $w$ so the side avoiding zero is exterior. Test that there is no sample point strictly on that exterior side. Singular tuples can be ignored. Give this tuple a weight for $f_i$ as follows: average over a uniform unit vector $c$ the number of subsets $I\subseteq[d]$, $|I|=i+1$, for which
$$
 c=\sum_{r'=1}^d \lambda_{r'} y_{r'},\qquad
 \lambda_{r'}\ge0\ \ (r'\notin I).
 \tag{9}
$$
This lies in $[0,2^d]$. When $0\in\operatorname{int}P$ the tested tuples are exactly its facets almost surely. For a face on labels $I$, maximize $c\cdot z$ over the dual face of the polar polytope given by $y_i\cdot z=1$ for $i\in I$. The vertices there correspond to all containing facets. At the vertex for the tested facet the criterion for maximizing is precisely (9), because the remaining active constraints are $y_{r'}\cdot z\le1$ and the $d$ active normals form a basis. If a coefficient is negative, the direction decreasing just that active coordinate is feasible for a small step and improves the objective. The maximizing vertex is unique for almost every $c$, so the weights summed over tested tuples count $f_i$ exactly.

Take a nonnegative Lipschitz function $\psi$ on $[0,\infty)$ supported in $[0,1]$ with $\psi(0)>0$. Multiply each weight by
$$
 \psi(|w-u|/\rho)/a_\rho,\qquad
 a_\rho=M\int_{S^{d-1}}\psi(|v-u|/\rho)\,dv,
$$
and sum the tested weights to give the face component at $u$. We have $a_\rho=a_0+O(\rho)$, $a_0=\int_{\mathbb R^k}\psi(|z|)\,dz>0$, by the tangent-plane chart. This proves (7) since on the exceptional event the scores and statistics are bounded by a polynomial in $1+n+N$, and all fixed moments of this polynomial grow at most polynomially.

### Localization

For later use we give detailed common bounds for these scores. For $2\le R\le c/\rho$ we can truncate at a probe $v$ as follows:

* In (8) take $0\le t\le R^2$ and test strict separation only by directions proportional to $v+\rho\lambda$, $\lambda\in L$, $|\lambda|\le R$. Strict separation means the value at the tested point is strictly greater than at all sample points.
* For faces, retain only tuples lying in a box at $v$ of horizontal size $C_1\rho R$ and inward depth at most $C_1\rho^2 R^2$ from the support plane. The directions still have to be in the support of the weight.

Both truncated scores depend only on sample points in a box of the same form with a larger constant $C_2$. Indeed $h(w)-p(v)\cdot w=O((\rho R)^2)$ for directions under consideration. For tuples, displacing $p(v)$ by the indicated horizontal and vertical distances changes its scalar product with such $w$ by $O((\rho R)^2)$. Possible points invalidating either test thus belong to a cap of height $O((\rho R)^2)$ at $w$, hence to the larger box at $v$ by the tangent-ball bounds and $|p(w)-p(v)|\lesssim |w-v|$. The depth estimate at $v$ follows also by expanding $h(v)-y\cdot v$ about the cap at $w$. This box has volume $O((\rho R)^{d+1})$. We can instead center both boxes at $u$ with $|u-v|\le \rho R$, increasing constants; this version will be used to couple two probes, with the inner tuple-box cut always made in the chosen common chart.

Write $\xi_n^{[R]}$ for either version. Uniformly in the probes,
$$
 \|\xi_n(v)\|_{L^p}\le C_p,\qquad
 \|\xi_n(v)-\xi_n^{[R]}(v)\|_{L^p}\le C_p e^{-c_pR^{d+1}} .
 \tag{10}
$$
To verify this, the existence of an empty cap centered at $w$ (no samples in its relative interior on the exterior side) of height at least
$c_1[(R\rho)^2+|w-v|^2]$
has probability at most $C e^{-c'R^{d+1}}$ for each fixed $c_1>0$, allowing *any* $w$. Split into the ball $|w-v|\le R\rho$ and dyadic annuli of radii $s\ge R\rho$. At scale $s$ cover by $O(1)$ directions within $\varepsilon s$, treating the inner ball at scale $R\rho$. Each cap in question contains a strictly smaller test cap at a net direction of height $c_2s^2$. Indeed points in the test cap are within $O(\sqrt{c_2}s)$ of its support point, and their gap at $w$ is at most $(c_2+C\varepsilon\sqrt{c_2}+C\varepsilon^2)s^2$. Choose $c_2,\varepsilon$ small. A test cap has volume at least $c_3s^{d+1}$ even up to the bounded largest scale, so the union bound over scales proves the probability estimate in both models.

A separating direction $w$ for (8) requires an empty cap of height at least
$$
 h(w)-[p(v)-\rho^2 t v]\cdot w
 \ \ge\ c_4(|w-v|^2+\rho^2 t)
$$
by the inner ball and $0\le\rho^2t\le r<r_0/2$. If $t>R^2$ or the direction is outside the truncation, this is of the required size. A tested facet with $|w-v|\le\rho$ and exterior cap height at most $(R\rho)^2$ has all vertices in the stipulated inner box by choosing $C_1$ large. Thus off the event just bounded the two versions are identical. The truncated scores have $L^{2p}$ norms bounded by a polynomial in $R$, by the volume of the larger box and the Poisson or binomial count moments. Telescope truncated versions at $R,2R,\ldots$ up to a last scale comparable to $1/\rho$, using Hölder and the exceptional event bound at each step. At the final scale the full score has a crude polynomial bound in $n+N+1$ and the exceptional probability is exponentially small in $n$. This proves (10).

In Poisson sampling, disjoint larger boxes give independence. Taking $R$ a sufficiently small multiple of $|u-v|/\rho$ and using the lower Lipschitz bound for $p$, or simply the moment bound when the ratio is small, gives
$$
 \big\|\operatorname{Cov}(\xi_n(u),\xi_n(v))\big\|
 \le C \exp(-c(|u-v|/\rho)^{d+1}).
 \tag{11}
$$

## 5. Two probes in a single chart

Work in the Poisson model. Fix $u$ and use horizontal space $u^\perp$. For $z\in u^\perp$, $|z|\le R$, put
$$
 v_z=\frac{u+\rho z}{|u+\rho z|},\qquad
 y=p(u)+\rho x-\rho^2 s u.
 \tag{12}
$$
Now $s$ points *inward*. Use the common-chart truncations for $u=v_0$ and $v_z$. Thus the inner and outer point boxes in $(x,s)$ are $|x|\le C_iR,\ 0\le s\le C_iR^2$, $i=1,2$, with $C_2$ sufficiently large relative to $C_1$.

In the outer box the transformed Poisson process has intensity one on the transformed body, and can be coupled to a unit-intensity Poisson process on
$$
 s\ge \tfrac12 x^\top Q^{-1}x,\qquad Q=Q(u)
$$
in that box, with disagreement probability at most $C R^{d+1}\omega(C\rho R)$, allowing an additional $C R^{d+2}\rho$ term. Indeed the boundary graph over the tangent plane has Hessian $Q^{-1}$ in inward height at zero. On horizontal radius $O(\rho R)$ its Hessian differs from this by at most $C[\omega(C\rho R)+\rho R]$. To see this directly, parametrize the graph by the normal $(u+b)/|u+b|$; its horizontal position relative to $p(u)$ is $\pi_{u^\perp}(\nabla h(u+b)-p(u))$, with derivative the compressed Hessian of $h$ there. Its inverse derivative is the Hessian of the inward height graph since the gradient of that graph is $b$. Uniform positive definiteness gives $|b|\lesssim\rho R$. Integrate twice and use the common Poisson process on the union of the two domains. The chart is valid in the entire box for small enough $c$ in $R\le c/\rho$, by compactness and the inner ball.

Here are the limiting truncated scores $\zeta_{u,R}(z)$, always using this *same* paraboloid process for the two probes.

* In the projection component use the prefactor from (8), integrate over $(j-1)$-planes $L$ in $u^\perp$, and multiply the integrand by $\det(Q|_L)$. In place of the inner $t$-integral of the indicator take
$$
 \left[
 \max_{\lambda\in L,\ |\lambda|\le R}
 \min_{(x,s)\ {\rm in\ the\ outer\ box}}
 \left\{s-(z+\lambda)\cdot x+
          \tfrac12 z^\top Qz+\lambda\cdot Qz\right\}
 \right]_{[0,R^2]},
 \tag{13}
$$
where brackets denote clipping and a minimum over no samples is $+\infty$.
* For a $d$-tuple in the inner box, write the unique interpolating graph $s=a\cdot x+b$ and test that all samples in the outer box are on or above it. Count it with smoothing factor $\psi(|a-z|)/a_0$. The limiting weight (9) uses the signs of the barycentric affine coefficients of the vector
$$
 c_{\rm tan}-\frac{c\cdot u}{p(u)\cdot u}\,p(u)_{\rm tan}
$$
relative to $x_1,\ldots,x_d$, **with coefficient sum zero**: explicitly solve $\sum \mu_i x_i$ equal to this vector and $\sum\mu_i=0$, and test $\mu_i\ge0$ on the complementary labels. Here the subscript means orthogonal projection to $u^\perp$, and $c$ is again averaged over the unit sphere. Degenerate tuples are null.

We justify these replacements quantitatively. Constants denoted by $C$ in polynomial factors can increase from line to line. Transport $L$ by the minimal rotation $U_z$ taking $u$ to $v_z$ (identity for $z=0$). For projection tests the directions can be left unnormalized as $w=v_z+\rho U_z\lambda$. The scalar product with $w$ of
$p(v_z)-\rho^2 t v_z-y$, divided by $\rho^2$, is the expression in braces in (13) minus $t$, up to an error
$C R^C(\omega(C\rho R)+\rho)$.
In fact the tangent part of $p(v_z)-p(u)$ equals $\rho Qz+O(\rho R\omega(C\rho R))$; its normal component is $-\tfrac12\rho^2 z^\top Qz+O(\rho^2R^2\omega(C\rho R))$ by Taylor expansion of $h(u+\rho z)$ and homogeneity. Also $w_{\rm tan}=\rho(z+\lambda)+O(\rho^2R^2)$, $w\cdot u=1+O(\rho^2R^2)$ and $w\cdot v_z=1$. Taking a maximum of minima and clipping preserves the uniform error bound; this is why no estimate of the probability of near-tangencies in (13) is needed. The determinant in (8) differs from its limit by $O(\omega(C\rho R)+\rho R+\rho^2 R^2)$ uniformly.

For faces, the exterior normal in the chart is exactly $(u+\rho a)/|u+\rho a|$ when the slope is relevant. More explicitly, nonzero weight in either formula implies $|a|\le C R$ since $v_z$ is near $u$. For such slopes, the direction with positive $u$ component has positive supporting-plane intercept relative to the origin, as $p(u)\cdot u$ is bounded away from zero and the tuple lies in the inner box. If the tuple has nonzero original weight, the normal is necessarily in this hemisphere. Thus the outer-box comparison is exact; a different choice of side at other slopes is immaterial. The smoothing factor changes by $O(\rho R^C)$ by Lipschitz continuity.

To justify the coefficient signs, put $h_u=p(u)\cdot u$, $p_T=p(u)_{\rm tan}$. For a tuple in (12) set $\mu_i^\rho=\rho\lambda_i$ in (9). The system becomes
$$
 \sum_i \mu_i^\rho\big(x_i+\rho s_i p_T/h_u\big)
     = c_{\rm tan}-(c\cdot u)p_T/h_u,\qquad
 \sum_i \mu_i^\rho(1-\rho^2 s_i/h_u)=\rho(c\cdot u)/h_u .
$$
Cramer's denominator and each numerator differ from their limiting determinants by at most $C\rho R^C$. We spell out a small-value bound to avoid any uniform general-position assumption. For $0<\varepsilon<1$, except on a set of $d$-tuple Lebesgue measure at most $C R^C\varepsilon$, the successive distances of $x_i$ to the affine span of the preceding $x$'s, for $2\le i\le d$, are all at least $\varepsilon$. This follows by Fubini and the volume bound for a slab of thickness $2\varepsilon$ in the horizontal box, since at each step that span has positive codimension. Hence the absolute limiting denominator is at least $\varepsilon^{d-1}$. Each limiting numerator is a linear functional in $c$ of norm at least $\varepsilon^{d-1}/(C R)$: for horizontal $c$ it is the denominator times the gradient of the corresponding affine barycentric coordinate, of norm at least $1/(C R)$. The fraction of unit $c$ for which such a numerator has absolute value at most $C\rho R^C$ is at most $C R^C\rho/\varepsilon^{d-1}$, by the spherical equatorial band estimate (using one if needed). If the denominator comparison itself fails the same upper bound with a suitable constant is at least one. Taking $\varepsilon=\rho^{1/(2d)}$ and integrating over tuples by the Poisson factorial moment formula bounds the expected total weight error from signs by $C R^C\rho^{1/(2d)}$.

Both coupled truncated scores, including their limits, have fourth moments bounded by a polynomial in $R$ from the outer-box count. First compare formulas on the same paraboloid process. The deterministic errors in the projection part are already bounded in $L^2$ by $C R^C(\omega(C\rho R)+\rho)$; the smoothing-factor error is bounded by $C\rho R^C$ in $L^2$ using the tuple count. For the sign errors only, an $L^1$ error $e$ and fourth norm $O(R^C)$ give an $L^2$ error at most $C R^C e^{1/3}$ by interpolation. These bounds transfer to means and second moments by Cauchy–Schwarz at the cost of polynomial factors in $R$. For the process mismatch itself a bound linear in its intensity cost holds directly for the first and second moments: the random counts in the intersection and the two differences of the domains are independent Poisson counts. On at least one point in the symmetric difference, the expectation of any fixed polynomial in the total count is at most a polynomial in $R$ times the mean count of the difference, by bounding the indicator by that count and using Poisson moments. Thus with
$H_R(u,z)=\operatorname{Cov}(\zeta_{u,R}(0),\zeta_{u,R}(z))$
we have, for some $\alpha>0$,
$$
 \|\operatorname{Cov}(\xi_n(u),\xi_n(v_z))-H_R(u,z)\|
 \le C e^{-cR^{d+1}}+
 C R^C\big(\omega(C\rho R)+\rho^\alpha\big).
 \tag{14}
$$
In this estimate (10) was used to undo truncation. No constants require nondegenerate random tuples uniformly.

For each fixed $u,z$ the $H_R(u,z)$ have a limit $H(u,z)$ as $R\to\infty$: compare two radii by (14) and let $\rho\to0$ first. In particular $\|H-H_R\|\le C e^{-cR^{d+1}}$ for $|z|\le R$. By (11) the limit has integrable decay $C e^{-c|z|^{d+1}}$. The construction is rotation-covariant in the tangent coordinates; one may use measurable frames, or work in finitely many charts. Define
$$
 \boxed{\displaystyle\quad
 \Gamma_K=\int_{S^{d-1}}\int_{u^\perp} H(u,z)\,dz\,du .
 \quad}
 \tag{15}
$$
By (7), the normalized Poisson covariance is, up to exponentially small errors, the integral over $u,v$ of $M\operatorname{Cov}(\xi_n(u),\xi_n(v))$. The contribution at distances greater than a constant times $\rho R$ is $O(e^{-cR^{d+1}})$ by (11). In the hemisphere chart (12), $M\,dv_z=(1+\rho^2|z|^2)^{-d/2}dz$. Integrate (14) on $|z|\le R$, using this Jacobian and absorbing polynomial factors into constants or smaller exponential rates. This proves (2) for Poisson sampling and hence the claimed convergence by first fixing $R$, then taking $R\to\infty$.

## 6. The fixed Gaussian limit and the binomial model

For smooth $K$, (6) and the Poisson covariance limit give strict positivity on retained coordinates and on every diagonal. Dehn–Sommerville and the exponential estimate in §3 then give exactly rank $d+q$. We give a short argument for joint convergence and covariance transfer so a marginal normal approximation or an unquantified change of model is not required.

Take $R_n=(A\log n)^{1/(d+1)}$ with a sufficiently large fixed $A$. In (7) substitute the truncated scores (10) in their own charts and denote the resulting integral times $M$ by $X'$. By Minkowski in (7), (10), in both models
$$
 \|X-X'\|_{L^4}\le n^{-10}
$$
for large $n$. Partition the sphere by nearest centers of a maximal $\rho$-separated set, breaking ties measurably. There are $O(M)$ cells, of area at most $C/M$ and diameter at most $2\rho$. In the Poisson model the cell contributions to $X'$ have all fixed moments bounded uniformly by (10). They have a dependency graph of maximum closed neighborhood size $O((1+R_n)^k)$, joining centers within $C\rho R_n$ by the disjoint-box argument of (11). In particular two disjoint groups with no joining edge are independent.

For a fixed scalar linear combination, the $l$-th cumulant of the sum is bounded for each fixed $l\ge3$ by
$$
 C_l M(1+R_n)^{k(l-1)} .
$$
Indeed expand into joint cumulants. These are bounded by Hölder and the moment formula for cumulants and vanish if the positions, joining equal or neighboring indices, are disconnected. The latter property follows by factoring the moment generating function for independent groups as a formal power series and taking its formal logarithm, so no exponential moments are needed. Count connected ordered tuples by one of the finitely many labeled spanning trees. On the scale $\sqrt M$ these cumulants tend to zero. The centered second moments converge by §5, so convergence of all fixed moments to Gaussian moments, moment determinacy and Cramér–Wold give (1) for Poisson sampling. This includes degenerate projections and also gives
$$
 \mathbb E_{\rm Pois}|X'-\mathbb E_{\rm Pois}X'|^4=O(M^2).
$$

The truncated integral depends only on a deterministic boundary layer of volume $p_n\le C(\rho R_n)^2$. Indeed points in each outer box belonging to $K$ are within that distance of the support plane, hence at most that far from the boundary; a layer of thickness $a$ has volume $O(a)$ by comparison with an inner homothetic copy. Under binomial sampling its restriction has likelihood ratio against the Poisson law
$$
 D(h')=\frac{\mathbb P\{\operatorname{Pois}(n(1-p_n))=n-h'\}}
             {\mathbb P\{\operatorname{Pois}(n)=n\}},
$$
where $h'$ is the number of points in the layer and the numerator is zero if $h'>n$. Stirling at the numerator's mode gives $0\le D\le 1+C(p_n+1/n)$. As $\mathbb E_{\rm Pois}D=1$, we get $\mathbb E_{\rm Pois}(D-1)^2\le C(p_n+1/n)$. Thus distributions transfer with vanishing total variation error. By the fourth moment bound and Cauchy–Schwarz, the first and second moments of $(X'-\mathbb E_{\rm Pois}X')/\sqrt M$ in the two models differ by $O(\sqrt{p_n+1/n})$. Undoing truncation proves (1) for the binomial model with its actual mean and (2) with a possibly smaller $\alpha$. Positivity of the limiting diagonal gives the same estimate for correlations by local Lipschitz continuity of normalization. If the boundary is $C^{2,\beta}$ with positive curvature, the inverse Gauss map is $C^{1,\beta}$ locally, so $\omega(s)=O(s^\beta)$ is available; take $R=R_n$ in (2). This completes Theorem 1.

## 7. A uniform nondegeneracy and whitening result without smoothness

We give the extra geometry for (3); it is independent of the paraboloid argument. Put $t=1/n$, $v(x)$ equal to the least cap volume at $x$, and $M_x=K\cap(2x-K)$. By the [economic cap covering of Bárány–Reitzner, §3, in particular (3.3)](https://www.renyi.hu/~barany/cikkek/121.pdf#page=6) one can take $\asymp_d m$ centers $x$ of depth $t$ whose half Macbeath regions $x+\tfrac12(M_x-x)$ have disjoint interiors. We adapt their local lower-bound construction, thinning before the probability step.

In coordinates centered at any interior $x$ with $B^d\subseteq M_x-x\subseteq dB^d$ by John's theorem,
$$
 |M_x|\asymp_d v(x),\qquad
 y-x\in C_d\frac{s}{v(x)}(M_x-x)
 \quad\text{if }x,y\text{ share a cap of volume }s.
 \tag{16}
$$
Here volumes transform together and the statements are affine invariant. For completeness, in normalized coordinates the minimum cap volume is bounded below by the half ball. It is bounded above as well: the directions $u$ with $2d^2 u\in K$ cannot have zero in their convex hull. Otherwise among at most $d+1$ directions representing zero some coefficient is at least $1/(d+1)$, implying the opposite point $-2du$ lies in $K$, contrary to the size of $M_x$. A separating halfspace through zero now cuts a cap inside the ball of radius $2d^2$. For the second estimate, $M_z-z$ at $z=(x+y)/2$ contains $\tfrac12(M_x-x)$ and $\pm(y-x)/2$, and has volume at most $2s$ by symmetry. A cone over a perpendicular half-unit disk proves the estimate.

For each center work in these normalized coordinates, with last axis the outward normal of a minimizing cap through zero. Call its enlargement from $\{s\ge0\}$ to $\{s\ge-1\}$ within the body $E_x$ (here $s$ is vertical position). This has volume at most $2^d t$ in original coordinates: contract about a highest point, of height at least one, by factor $1/2$. Hence $E_x$ lies in a fixed dimensional ball in the normalized coordinates by (16). Every point outside it has horizontal norm bounded by $C_d|s|$ by taking the segment to zero and intersecting $s=-1$. Choose the anchors inside the horizontal disk of radius $1/3$ and the small cylinder as in §3, so the boxes lie inside $\tfrac12(M_x-x)$ in centered coordinates and the segment condition holds. All constants can now be dimensional. The affine chart back to original coordinates has Jacobian comparable to $t$, and multiplying the volume increment by $n$ puts its coefficient in a fixed compact subinterval of $(0,\infty)$.

To thin, join centers if any box at one meets the other exclusion cap. The degree is bounded dimensionally: at such a meeting point $z$ the region $M_z-z$ contains half of the centered Macbeath region of the box center by convexity, so $v(z)\gtrsim_d t$ by (16). Both $E_x,E_y$ contain $z$, so (16) places their union inside $z+C_d(M_z-z)$. Conversely for $w\pm z'\in K$ and $w$ belonging to a cap $E$, one of $w\pm z'$ belongs to $E$, whence $M_w-w\subseteq E-E$. In particular $M_z-z\subseteq E_x-E_x$, which is bounded in the normalized coordinates at $x$. The full half Macbeath region at each neighbor $y$ is bounded there as well, since $M_y-y\subseteq E_y-E_y$. These disjoint regions have volume $\gtrsim_d t$ each in original coordinates, whereas the fixed normalized ball has volume $O_d(t)$ there. This proves the degree bound and gives an independent set of size $\gtrsim_d m$.

Apply §3 to this set and the volume-and-faces version of (5). It gives $\Sigma_Y\succeq c_d mI$ in either model. In particular the conclusion holds for varying bodies, without a uniform inradius in the original coordinates.

Finally we detail exactly what is used from the companion [*Uniform central limit theorems for random polytopes in arbitrary convex bodies*](UNIFORM-CLT.md), equations (2), (14)–(21). There $m\gtrsim_d(\log n)^{d-1}$; each coordinate of $Y$ has Poisson variance $O_d(m)$. With $b=m^{-1/(32d)}$ and some $\delta=\delta(d)>0$, there are vector approximations $Y^0,G=\sum_a G_a$ on a common wet region, of volume $p\lesssim_d m^{-1/(d+1)}$, such that
$$
 \|Y-Y^0\|_{2}\lesssim_d m^{-2}\quad\text{in both models},\qquad
 \|Y-G\|_{2,{\rm Pois}}\lesssim_d \sqrt m\, b^{\delta/2}+m^{-2}.
$$
The common construction uses the same exterior tuples, cap covering, and conditional expectation for every coordinate. The $G_a$ have a common Poisson dependency graph with $O_d(m(1+\log m)^{C_d})$ vertices, maximum closed neighborhood size $O_d(m^{1/32}(1+\log m)^{C_d})$, and $\|G_a\|_{4,{\rm Pois}}\lesssim_d(1+\log m)^{C_d}$. Both approximations are functions of the wet restriction. Thus the likelihood calculation of §6 transfers the $L^2$ bound on $Y^0-G$ to the binomial model as well. It also bounds binomial variances above by $C_dm$ using the Poisson variance upper bound on $G$ and centering at its Poisson mean.

For any unit coefficient vector, even depending on $K,n$, the corresponding linear combination of $G$ has Poisson standard deviation comparable to $\sqrt m$ by the new lower bound. On centering and dividing by this standard deviation, the scalar dependency-graph estimate (19) of the companion gives Kolmogorov error $O_d(m^{-1/8})$ and fourth moment $O_d(1)$ exactly as in its (20), since the moment and neighborhood bounds are unchanged up to constants. The first and second moments of this standardized scalar change by $O_d(\sqrt{p+1/n})$ under binomial sampling by §6. In the same normalization, replacing $G$ by $Y$ has $L^2$ cost $O_d(b^{\delta/2}+m^{-2})$ in both models. Changing to the actual mean and standard deviation therefore adds at most $O_d(\sqrt{p+1/n}+b^{\delta/2}+m^{-2})$ in $L^2$. Chebyshev at the square root of this error and bounded normal density yield a Kolmogorov power bound uniform in the coefficient vector. For any unit direction $a$ of the whitened statistic use the normalized coefficient vector proportional to $\Sigma_Y^{-1/2}a$: the resulting exactly standardized scalar is the desired projection. Cramér–Wold gives (3). No claim about whitening the extra exponentially small Poisson directions is intended.

