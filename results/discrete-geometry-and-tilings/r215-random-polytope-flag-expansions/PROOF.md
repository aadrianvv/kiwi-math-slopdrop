> **ID:** `R215` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2016
> **Target / Source:** [Calka–Yukich, Introduction (vi), p. 6](https://arxiv.org/pdf/1601.08025v1#page=6)
> **Verification Status:** ⬜ No Lean verification or computational proof
> **Scope & Prior-Work Credit:** Flag-additive leading variances for every fixed polytope, including nonsimple ones, and complete logarithmic expansions of means and covariances. Leading means and the leading variances for simple polytopes were known. No boundary process limit is claimed.
> **Epistemic Status:** Proposed AI-assisted proof, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED (AI full read) · [report](../../../review/reports/r215.md)

---

# Random hulls in fixed polytopes: flag-additive variances and full logarithmic expansions

## Statement

Let $`K\subset\mathbb R^d`$ be a fixed full-dimensional polytope of volume one, $`d\ge2`$. A complete flag consists of faces $`F_0\subset F_1\subset\cdots\subset F_d=K`$, $`\dim F_i=i`$. Let $`\operatorname{flag}(K)`$ count such flags. Let $`P`$ be the hull of a homogeneous Poisson process of intensity $`n`$ on $`K`$ or of $`n`$ independent uniform points of $`K`$. Put

```math
 X=\big(n(1-|P|), f_0(P),\ldots,f_{d-1}(P)\big),
```

where $`f_i`$ counts nonempty $`i`$-faces. Use zero volume and counts on the empty hull, and count the hull itself as a face when its dimension is $`i`$.

**Theorem.** There exist a vector polynomial $`p_K`$, a matrix polynomial $`Q_K`$, each of degree at most $`d-1`$, and $`\eta>0`$ such that, in **both** models with the same polynomials,

```math
 \mathbb E X=p_K(\log n)+O_K(n^{-\eta}),\qquad
 \operatorname{Cov} X=Q_K(\log n)+O_K(n^{-\eta}).
 \tag{1}
```

Their degree-$`(d-1)`$ coefficients are

```math
 [z^{d-1}]p_K(z)=\operatorname{flag}(K)\,b_d,\qquad
 [z^{d-1}]Q_K(z)=\operatorname{flag}(K)\,\Gamma_d
 \tag{2}
```

with a universal vector and matrix defined by the orthant formula (13) below. The diagonal of $`\Gamma_d`$ is strictly positive. In particular the leading constants for the variances of volume and all face numbers are additive over flags, **without simplicity**. For example

```math
 \operatorname{Var}|P|=\operatorname{flag}(K)\,\Gamma_d(0,0)
        \frac{(\log n)^{d-1}}{n^2}
        +O_K\!\left(\frac{(1+\log n)^{d-2}}{n^2}\right)
```

with coordinate zero denoting scaled missing volume and coordinate $`i+1`$ denoting $`f_i`$. Positivity of the diagonal does not assert that the full covariance matrix is nonsingular. The assertion concerns each fixed polytope, not uniformity as its angles degenerate or the number of facets increases.

**Context.** [Calka–Yukich, Introduction (vi)](https://arxiv.org/pdf/1601.08025v1#page=6) identify flag-additivity of variance as the extension to general polytopes after proving the leading variance asymptotics for Poisson hulls in **simple** polytopes. For a simple polytope there are exactly $`d!`$ complete flags at each vertex: the incident facets can be dropped in any order. Thus (2) agrees with the per-vertex normalization of [their Theorems 1.3 and 1.4](https://arxiv.org/pdf/1601.08025v1#page=4), with $`F_{i,d}=d!\,\Gamma_d(i+1,i+1)`$ and $`V_d=d!\,\Gamma_d(0,0)`$. Their [introduction, p. 2](https://arxiv.org/pdf/1601.08025v1#page=2) traces the broader variance-asymptotics problem to Weil–Wieacker (1993).

Leading expectations are prior results: see [Bárány–Buchta](https://geodesic.mathdoc.fr/item/MAN_1993__297_3_165141/) for the earlier flag analysis and [Reitzner](https://www.sciencedirect.com/science/article/pii/S0001870804000775) for the leading face-number means. For planar polygons [Gusakova–Reitzner–Thäle, Theorem 1.1 and Remark 1.2](https://www.numdam.org/item/10.5802/ahl.180.pdf#page=4) already give the vertex mean and variance through the constant term in both models. We address the numerical variance extension and the full array (1), not independence of prescribed regional scores or a boundary process limit.

The method inserts one point at a time in a covariance identity. Its location is assigned to exactly one flag simplex. In the associated chart all the facets of the original polytope have regular equations in the ratios of successive scales. Sending all ratios to zero gives the same orthant in every flag, even at nonsimple vertices. We keep track of the transition regimes as well; inclusion–exclusion produces the entire polynomial in (1). The diagonal positivity uses the known general lower bound of [Bárány–Reitzner, Theorems 1.3 and 2.1](https://www.renyi.hu/~barany/cikkek/121.pdf#page=4). Constants in the proof may depend on $`K,d`$.

## 1. An insertion identity

For a finite configuration $`\mathcal P`$ write $`D_xX=X(\mathcal P\cup\{x\})-X(\mathcal P)`$ using the same scaling $`n`$. For $`0\le u\le1`$, let $`\mathcal P_u^1,\mathcal P_u^2`$ share a common Poisson process of intensity $`un`$ on $`K`$ and have independent remaining processes of intensity $`(1-u)n`$, all three components independent. Then

```math
 \operatorname{Cov}_{\rm Pois} X
 = n\int_K\int_0^1
 \mathbb E\left[D_xX(\mathcal P_u^1)\otimes D_xX(\mathcal P_u^2)\right]\,du\,dx .
 \tag{3}
```

Here $`a\otimes b=ab^\top`$. This is the Poisson covariance identity in shared-process form (see [Last–Penrose, Theorem 20.2](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf#page=226)). To see it directly, differentiate $`\mathbb E[X(\mathcal P_u^1)\otimes X(\mathcal P_u^2)]`$ in $`u`$. Increasing the common intensity adds a point to both arguments; decreasing the other intensities subtracts their separate differences. The resulting integrand is the product of the two differences. The differentiation rule follows by termwise differentiation of the Poisson count series, valid since the statistics are bounded by polynomials in the counts for fixed $`n`$. Integrate between independence and equality.

Define $`B_x`$ to have first coordinate the indicator of $`x`$ outside the old hull, and subsequent coordinates the numbers of $`i`$-faces of the new hull containing the inserted point, divided by $`i+1`$. For the latter take zero when $`x`$ is not a vertex. Then

```math
 \mathbb E_{\rm Pois} X=n\int_K\mathbb E B_x\,dx .
 \tag{4}
```

For the first coordinate this is Fubini. For the others count each simplicial face by its vertices and use the Poisson insertion identity (equivalently shift the count index in the Poisson series). In general position the small, lower-dimensional nonempty hulls are simplices too.

We use the locality of these two insertion vectors. If the old hull is full dimensional and all points including $`x`$ are in general position, both vectors are determined by the list of visible facets with their vertices, and the scaling. A facet is visible if $`x`$ is strictly beyond its plane. The volume increase is the sum of volumes of the pyramids from $`x`$ over these facets, since they cover the added region with disjoint interiors. If the list is empty both vectors vanish. Otherwise the facets containing $`x`$ after insertion are joins of $`x`$ to the horizon ridges, namely the ridges belonging to exactly one visible facet. Indeed a new facet through $`x`$ exposes a ridge of the old hull, and its normal is a positive combination of the two old normals there, so their inequalities at $`x`$ have opposite signs of slack. Conversely opposite signs give such a supporting plane by combination. All old nonvisible facets survive, and all old faces lost belong to visible facets. A subface of a visible facet belongs also to a nonvisible one exactly when it belongs to some horizon ridge: the containing facets are connected by ridge adjacency through that subface, by connectivity of the graph of its dual face in the polar after centering. Thus the new and lost faces can be read from the list. In particular the changes in counts and the numbers of incident faces are bounded by a dimensional constant times the length of the list.

## 2. Flag coordinates

Choose $`v_F`$ in the relative interior of each nonempty face, e.g. its vertex average. Subdivide $`K`$ by the simplices of complete flags, writing $`v_j=v_{F_j}`$ and $`e_i=v_i-v_0`$ for one such simplex. This is the usual subdivision obtained by coning recursively from the chosen point of each face to its subdivided boundary, so the simplices have disjoint interiors and cover $`K`$. The $`e_i`$, $`1\le i\le d`$, form a basis with absolute determinant $`J>0`$. For a point $`x=\sum_{i=0}^d\lambda_i v_i`$ in the simplex interior put

```math
 s_i=\sum_{j=i}^d\lambda_j,\quad s_0=1,\quad s_{d+1}=0,\qquad
 \sigma_i=s_i/s_{i-1},\quad g_i=-\log\sigma_i\quad(1\le i\le d).
```

The $`g_i`$ run independently over $`(0,\infty)`$. The physical chart, its intensity and the integration Jacobian are

```math
 y\longmapsto x+\sum_{i=1}^d s_i e_i y_i,\qquad
 r=nJ\prod_i s_i=nJ\exp(-\textstyle\sum_i a_i g_i),\quad
 a_i=d+1-i,\qquad n\,dx=r\,dg_1\cdots dg_d.
 \tag{5}
```

In fact $`d\lambda_1\cdots d\lambda_d=ds_1\cdots ds_d`$ in absolute volume and the derivatives of the $`s_i`$ in the $`g_j`$ form a triangular matrix with diagonal $`-s_i`$. In chart coordinates the inserted point is zero, the intensity is $`r`$, and the volume-change multiplier is also $`r`$.

For $`\sigma\in(0,1)^d`$ write $`K_\sigma`$ for $`K`$ in this chart. It extends as a polyhedral region for all $`\sigma\in[0,1]^d`$, possibly unbounded. Indeed, for any defining affine facet inequality $`\ell\ge0`$, let $`j`$ be the first index with $`\ell(v_j)>0`$. This holds for every later index too, by the face inclusions. Divide the inequality in the chart by $`s_j`$. Its constant term and vector of linear coefficients become

```math
 \sum_{i=j}^d\frac{s_i-s_{i+1}}{s_j}\ell(v_i),
 \qquad
 \left(\frac{s_i}{s_j}[\ell(v_i)-\ell(v_0)]\right)_{1\le i\le d}.
 \tag{6}
```

Coefficients with $`i<j`$ are zero. All other ratios involve only products of the $`\sigma_i`$, extended as polynomials to the closed cube; $`s_{d+1}/s_j`$ means zero. The constant term is a convex combination of strictly positive numbers, hence bounded away from zero. The coefficients are bounded and Lipschitz there, even when several successive scales vanish simultaneously. In particular all $`K_\sigma`$ contain a common ball $`B(0,b)`$ for some $`b>0`$. At the origin of parameter space,

```math
 K_{\mathbf0}=[-1,\infty)^d .
 \tag{7}
```

Facets with $`j=0`$ have become positive constants; the others give precisely $`1+y_j\ge0`$. Each $`1\le j\le d`$ occurs since the facets containing $`F_{j-1}`$ intersect in $`F_{j-1}`$, and some such facet does not contain $`F_j`$.

One useful consequence for the original body is that its wet part at volume $`t`$, the set of points contained in a cap of volume $`\le t`$, has volume

```math
 w_K(t)\le C t(1+|\log t|)^{d-1}\qquad(0<t\le1/2).
 \tag{8}
```

In fact a cap through $`x`$ has physical volume at least $`cJ\prod s_i`$ by the common ball. In (5) with $`n=1`$, the integral over $`\sum a_i g_i\ge\log(cJ/t)`$ is bounded by the right side by the standard simplex slice formula (or integrate $`e^{-v}v^{d-1}/[(d-1)!\prod a_i]`$ in $`v=\sum a_i g_i`$). Sum over the finitely many flags.

## 3. Uniform insertion bounds, including the transition regimes

Fix a flag. Use the boxes $`C_R=[-R,R]^d`$, $`R\ge R_0`$ large enough to contain $`B(0,b)`$. In a bounded region $`D=K_\sigma\cap C_R`$ take a Poisson process of intensity $`r>0`$ relative to Lebesgue measure. Let $`U_D`$ denote the two vectors consisting of the insertion differences at zero in $`(-r|\operatorname{conv}(\cdot)|,f_0,\ldots,f_{d-1})`$ and the incident scores $`B_0`$ from §1. We will prove for every fixed $`p\ge1`$

```math
 \mathbb E|U_D|^p\le C_p(1+|\log r|)^{C_p}e^{-c_p r}.
 \tag{9}
```

The constants are uniform in $`R,\sigma`$, including all faces of the parameter cube.

First, in any such $`D`$, for $`t>0`$ the union of caps through zero of volume $`\le t`$ is empty for $`t<c_0`$ by the common ball, and otherwise has volume at most

```math
 C t(1+\log^+ t)^{d-1}.
```

Here and below a cap through zero means a cap *containing* zero. For any such cap, one half of the common ball cut by a central plane belongs to the cap. This half-ball contains a ball of fixed positive radius, so by the cone volume bound every point of the cap has norm $`\le C t`$ for $`t\ge c_0`$. Intersect $`D`$ with $`C_{Ct}`$ and triangulate this polytope radially from zero, using a bounded number of simplices since the number of defining inequalities is bounded. On a simplex with edge vectors $`z_i`$ from zero and absolute determinant $`J'`$, write a point $`y`$ of the cap as $`\sum b_i z_i`$. The coordinate box $`0\le b'_i\le b_i`$ lies in the simplex, and at least half its volume lies in the cap, since its center $`y/2`$ does. Hence $`J'\prod b_i\le 2t`$. Integrating this product constraint on $`[0,1]^d`$ gives an upper bound $`C t(1+\log^+(J'/t))^{d-1}`$ for that simplex, by logarithmic coordinates. Since $`J'\le C t^d`$, summing proves the claim. Importantly, no angular regularity of the chart polytopes was used.

For a full-dimensional old hull, group the visible facets by volumes of their exterior caps in $`D`$, with ranges $`(t/2,t]`$ for $`t=2^j c_0`$, $`j\ge1`$ (decrease $`c_0`$ so the minimum is strictly larger). Let $`H_t`$ count the facets in one group, setting it to zero on lower-dimensional hulls. Each defining vertex lies in the preceding union, and all remaining points outside a defining tuple must miss that cap's strict exterior. For each positive integer $`p`$, expansion of the $`p`$-th power and Poisson insertion give

```math
 \mathbb E H_t^p
 \le C_p e^{-rt/2}
 \sum_{l=1}^{dp}\big[C r t (1+\log^+ t)^{d-1}\big]^l .
```

Indeed sort by the number $`l`$ of distinct labels used in the $`p`$ defining tuples. For any positions of those labels the first exterior side is fixed by zero, and avoiding its open cap suffices as a necessary condition on the rest; ignoring all other tests is an upper bound. This factorial integral rule follows as for (4) by shifting the count by $`l`$.

On full-dimensional hulls the norm is at most $`C\sum_t (1+rt) H_t`$ by §1. Summing $`L^p`$ bounds gives (9): for $`rt\le1`$ the factor $`(rt)^{1/p}`$ sums geometrically and $`\log^+ t\le|\log r|`$; for $`rt>1`$ use $`\log^+ t\le |\log r|+\log(rt)`$ and exponential decay, retaining an exponential in $`r`$ since $`t\ge c_0`$. If the count is at most $`d`$, the norm is $`O(1+r|D|)`$ and this event has probability $`e^{-r|D|}\sum_{i=0}^d(r|D|)^i/i!`$, sufficient since $`|D|`$ is bounded below. This proves (9), also for nonintegral orders by increasing the order.

Next couple nested truncations by a common process. Uniformly over $`R'\ge R\ge R_0`$,

```math
 \mathbb P\{U_{K_\sigma\cap C_R}\ne U_{K_\sigma\cap C_{R'}}\}
 \le C R^C e^{-c r R}.
 \tag{10}
```

If $`K_\sigma\subseteq C_R`$ there is nothing to prove. Otherwise $`K_\sigma\cap C_R`$ has volume at least $`c R`$ by coning the common ball to distance $`R`$, so the probability that its sample contains at most $`d`$ points is at most $`Ce^{-c r R}`$. When the inner sample has full-dimensional hull, the visible facet list is unchanged unless a halfspace containing zero and a point of $`K_\sigma`$ outside $`C_R`$ has strict interior empty of inner samples. Indeed a lost visible facet has an outside violator of its inequality, and any new visible facet using an outside point has such an empty halfspace. A new visible supporting tuple of old points alone was already visible. The same facet list suffices by §1.

To bound that event take a normal $`w`$ with halfspace $`w\cdot y\ge a`$, $`|w|=1,\ a\le0`$. Along the segment from zero to the indicated exterior point take a point $`z`$ of norm $`R/2`$, so $`w\cdot z\ge a`$. The ball $`B(bw/2,b/4)`$ lies in the common ball. The convex combinations $`(1-\theta)y+\theta z`$ with $`y`$ in this smaller ball and $`0\le\theta\le 1/2`$ belong to $`K_\sigma\cap C_R`$, have volume at least $`cR`$ together, and have scalar product at least $`a+b/8`$. Here the scalar product bound uses $`(1-\theta)b/4+\theta a\ge a+b/8`$ since $`a\le0`$. Use an angular net of mesh $`c'/R`$ for sufficiently small $`c'`$ together with a threshold grid of mesh $`b/64`$ on $`[-2\sqrt d R,2\sqrt d R]`$. For $`a\ge- \sqrt d R`$ choose a nearby net direction and a threshold between $`a+b/32`$ and $`a+b/16`$; the scalar product error on $`C_R`$ is less than $`b/64`$, so this test cap is strictly inside the halfspace on $`C_R`$ and still has volume at least $`cR`$. If $`a<-\sqrt d R`$ the entire inner sample region is in the strict exterior, so there can be no inner points at all. There are $`O(R^C)`$ tests, and their empty probabilities are at most $`e^{-crR}`$ when their volumes are at least $`cR`$. This proves (10).

For any $`\sigma`$ including unbounded charts, define $`U_\sigma`$ by taking the limit along integer box sizes driven by the same Poisson process. The summable bound (10) on successive changes gives eventual equality almost surely for fixed $`r`$, and (9) gives convergence in every fixed $`L^p`$. For instance, uniform boundedness in $`L^{2p}`$ gives uniform integrability of the $`p`$-th powers. This is just a definition by local stabilization; no global face count or finite volume of an infinite hull is being used. In bounded charts the limit is the ordinary insertion. Write $`D_\sigma,B_\sigma`$ for the two vectors.

## 4. Hölder dependence on the flag ratios

Use the following array of local expectations, collecting the two types for convenience:

```math
 G(\sigma,r)=
 \left(\mathbb E B_\sigma,\quad
 \int_0^1 \mathbb E[D_\sigma(\mathcal P_u^1)\otimes D_\sigma(\mathcal P_u^2)]\,du\right),
```

where the coupling in the chart has individual intensity $`r`$ and common intensity $`ur`$. The parameters of the fixed flag in $`G`$ are suppressed. These functions are measurable, for instance by going through finite boxes and their Poisson count integrals. We claim that for some $`\alpha,c>0`$,

```math
 \begin{aligned}
 |G(\sigma,r)|&\le C e^{-cr}(1+|\log r|)^C,\\
 |G(\sigma,r)-G(\sigma',r)|
 &\le C e^{-cr}(1+r^{-1/2})\,|\sigma-\sigma'|^\alpha.
 \end{aligned}
 \tag{11}
```

The first follows from (9). For the second put $`\Delta=|\sigma-\sigma'|\in(0,1]`$. The symmetric difference inside $`C_R`$ of the two chart regions has volume at most $`C(1+R)^{d+1}\Delta`$. Indeed by (6) a sign difference for a defining inequality requires its absolute value to be at most $`C(1+R)\Delta`$. If this is not small compared with the positive lower bound on its constant term, the volume estimate is trivial. Otherwise the gradient of that inequality has size at least $`c/R`$ whenever this slab meets $`C_R`$, and the bound follows by slicing. Sum over the fixed list of facets.

Couple by the same three processes on the union of the two regions in the box. The probability of a point in the difference is at most $`Cr(1+R)^{d+1}\Delta`$. Combine this with (10) for the full charts by letting $`R'`$ increase. By (9) and Cauchy–Schwarz, the error in the two expectations is at most

```math
 C e^{-cr}(1+|\log r|)^C
 \left[R^C e^{-crR} + r(1+R)^{d+1}\Delta\right]^{1/2},
```

also bounded by twice the first estimate of (11). Choose $`R=R_0(1+r^{-1})\Delta^{-1/(2(d+1))}`$. The bracket is at most $`C(1+r+r^{-C})\Delta^{1/2}`$: the first exponential absorbs arbitrary powers of $`\Delta^{-1}`$ and the other terms are polynomial. Interpolate with the trivial bound by taking a sufficiently small positive power of this gain so the negative powers of $`r`$ together with the logarithms cost at most $`r^{-1/2}`$ for $`r\le1`$. Absorb large positive powers into the exponential when $`r\ge1`$. This proves (11); larger $`\Delta`$ is immediate.

## 5. Integrating over scales

From (3)–(5) the joint array of the expectation and covariance in the Poisson model is the sum over flags of

```math
 \int_{g_i>0} r\,G((e^{-g_i})_{i=1}^d,r)\,dg,\qquad
 r=nJ\exp(-\textstyle\sum_i a_i g_i).
```

Absolute convergence follows from (11). For $`I\subseteq[d]`$ define

```math
 G_I(g_I,r)=\sum_{S\subseteq I}(-1)^{|I|-|S|}G(\sigma^S,r),
 \qquad \sigma_i^S=e^{-g_i}{\bf1}_{i\in S}.
```

Summing over $`I`$ recovers the integrand's $`G`$. In particular $`G_\varnothing=G(\mathbf0,r)`$. For nonempty $`I`$, pair terms differing at an index with largest $`g_i`$ in $`I`$. By (11),

```math
 |G_I(g_I,r)|\le C e^{-cr}(1+r^{-1/2})e^{-c\sum_{i\in I}g_i}.
```

The same bound works for the empty set.

Let $`l=d-|I|\ge1`$. Set $`A_I=\sum_{i\in I} a_i g_i`$. Slice the remaining variables at $`\sum_{i\notin I}a_i g_i=v`$, with density $`v^{l-1}/[(l-1)!\prod_{i\notin I}a_i]`$, and substitute $`r=nJ e^{-A_I-v}`$. Their integrated contribution is

```math
 \frac{1}{(l-1)!\prod_{i\notin I}a_i}
 \int_{\mathbb R_+^{|I|}}\int_0^{nJ e^{-A_I}}
 G_I(g_I,r)\big(\log(nJ/r)-A_I\big)^{l-1}\,dr\,dg_I.
 \tag{12}
```

Extend the upper limit to infinity, using the ordinary polynomial even where the argument is negative. The error is $`O_K(n^{-\eta})`$ for small enough $`\eta>0`$: on the added range, $`|\log(nJ/r)-A_I|=\log(r e^{A_I}/(nJ))`$, whose $`(l-1)`$-st power is bounded by a constant times $`(r e^{A_I}/(nJ))^\eta`$. This is integrable with the displayed bound on $`G_I`$ after taking out $`n^{-\eta}`$. For $`I=[d]`$ there are no remaining variables, but its entire integral is $`O_K(n^{-\eta})`$ too: use $`1=(r e^{A_I}/(nJ))^\eta`$ and boundedness of $`r^{1+\eta}e^{-cr}(1+r^{-1/2})`$. Thus no part of the transition regions was discarded without an estimate.

The extended integrals in (12) are polynomials in $`\log n`$ of degree at most $`l-1`$ with absolutely convergent coefficients. Only $`I=\varnothing`$ can contribute at degree $`d-1`$. Since $`\prod_i a_i=d!`$, the universal array per flag is exactly

```math
 \boxed{\displaystyle\quad
 (b_d,\Gamma_d)=\frac1{d!(d-1)!}\int_0^\infty G(\mathbf0,r)\,dr .
 \quad}
 \tag{13}
```

It is independent of the entire original flag and polytope by (7) and the intrinsic definition of insertion in the chart; in particular the simplex determinant $`J`$ contributes only to lower powers through $`\log(nJ)`$. This proves the Poisson expansion.

For positivity of the diagonal, the known lower bounds in [Bárány–Reitzner](https://www.renyi.hu/~barany/cikkek/121.pdf#page=3) give variance at least $`c_d n w_K(1/n)`$ for each coordinate at the scaling of (1). The wet part has $`n w_K(1/n)\gtrsim_K(\log n)^{d-1}`$, also seen directly in the flag charts: for each $`1\le j\le d`$ choose one facet inequality in (6) starting at $`j`$. The sum of these $`d`$ normalized affine functions is bounded at zero and nonnegative on $`K_\sigma`$. Their linear parts form an upper triangular matrix with fixed positive diagonal, so the halfspace where the sum is at most its value at zero cuts a region of bounded volume in the chart (map it into the positive simplex by these functions). Thus points with $`J\prod s_i\le c/n`$ are wet. Integrating as in (8) gives the stated lower bound. It suffices equally to use positive variance constants in the known simple-polytope case. This establishes the strict diagonal assertion.

## 6. Fixed sample size, including the constant term

Here $`n`$ is an integer. Choose an interior point $`o`$ of $`K`$ as origin. With probability $`1-O(e^{-cn})`$ in either model it lies inside the hull: it suffices to hit small balls around the vertices of an interior simplex surrounding $`o`$. For each unordered $`d`$-tuple, use the exterior halfspace avoiding $`o`$ and test that it contains no other point strictly beyond its plane. On the interior event these tuples correspond exactly to the facets in general position.

Each tested tuple can be scored locally. For the volume component give it $`n`$ times the volume of the part of $`K`$ in the cone from $`o`$ through its simplex and strictly beyond the plane. Radial projection partitions the missing volume this way up to null sets. For face counts, write the tuple vectors relative to $`o`$ as $`y_1,\ldots,y_d`$ and choose a uniform unit vector $`c`$. For $`f_i`$ use the average over $`c`$ of the number of subsets $`I\subseteq[d]`$, $`|I|=i+1`$, for which the coefficients of $`c`$ in the basis $`(y_j)`$ are nonnegative outside $`I`$. Ignore singular tuples. To verify the count, maximize $`c\cdot z`$ on the dual face corresponding to $`I`$ in the polar of the centered hull. Its vertices correspond to containing facets, and at the tested vertex the active inequalities are $`y_j\cdot z\le1`$, with equality constraints for $`j\in I`$. The coefficient criterion is necessary and sufficient: a negative coefficient off $`I`$ permits a small improving move decreasing just that active coordinate, whereas nonnegative coefficients prevent improvement. The maximum is unique for almost every $`c`$, proving that summing the scores counts each face exactly once.

Keep only tuples whose exterior cap in $`K`$ has volume at most $`\tau=C_0(\log n)/n`$ for large fixed $`C_0`$. The sum $`X'`$ of their scores is a function of the sample in the deterministic wet part at $`\tau`$, since all defining points and emptiness tests lie there. For $`n/2\le N\le 2n`$, conditional on the count, the probability of any tested tuple of larger volume is at most $`C n^d(1-\tau)^{N-d}`$. Both $`X`$ and $`X'`$ have magnitude bounded by a polynomial in $`1+n+N`$. By taking $`C_0`$ sufficiently large and using Poisson count tails and the interior event,

```math
 \|X-X'\|_{L^4}\le n^{-10}
```

for large $`n`$ in both models.

By (8) the wet volume $`p=w_K(\tau)`$ is $`O_K((\log n)^d/n)`$. Under the Poisson model the count in the wet part has mean $`np`$ and every tested tuple scores $`O(1+\log n)`$, so $`\mathbb E_{\rm Pois}|X'|^4\le C(1+\log n)^C`$. On the wet restriction the binomial likelihood ratio against Poisson at retained count $`h`$ is

```math
 L(h)=\frac{\mathbb P\{\operatorname{Pois}(n(1-p))=n-h\}}
            {\mathbb P\{\operatorname{Pois}(n)=n\}},
```

zero if $`h>n`$. Stirling at the numerator's mode gives $`0\le L\le 1+C(p+1/n)`$. Indeed the maximum mass at Poisson mean $`m=n(1-p)`$ is $`(2\pi m)^{-1/2}(1+O(m^{-1}))`$, while the denominator equals $`(2\pi n)^{-1/2}(1+O(n^{-1}))`$. Since $`\mathbb E_{\rm Pois}L=1`$, $`\mathbb E_{\rm Pois}(L-1)^2\le C(p+1/n)`$. By Cauchy–Schwarz the first and second moments of $`X'`$ in the two models differ by at most $`C n^{-1/2}(1+\log n)^C`$. For the second moments use $`\|\,(X')_i(X')_j\|_2\le\|X'\|_4^2`$ under the Poisson law. The same order, with changed polynomial factor, holds for the covariance and after undoing truncation. Reducing $`\eta`$ if needed gives exactly the same polynomials in both models, not just the same leading terms. This completes the proof.
