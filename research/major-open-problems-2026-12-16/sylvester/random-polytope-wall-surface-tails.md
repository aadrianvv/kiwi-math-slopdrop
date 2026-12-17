# Exact surface-loss tails above the logarithmic scale

Let $K\subset\mathbb R^d$, $d\ge3$, be a fixed full-dimensional polytope, with facets (walls) $H$ and outward unit normals $\nu_H$. Sample on $\partial K$ with probability measure $\mu$ of density $g_H$ in surface measure on each wall. Assume the $g_H$ are bounded above and bounded away from zero and extend continuously to their walls; they need not agree across walls. Let $Q_n$ be the hull of $n$ iid samples or of a Poisson sample of mean $n$. Put
$$
 U_n=\mu(\partial K\setminus Q_n),\quad
 \Delta_{d-1}=V_{d-1}(K)-V_{d-1}(Q_n),\quad
 \Delta_d=\operatorname{Vol}_d(K\setminus Q_n),
$$
with $2V_{d-1}$ the surface area of a full-dimensional body.

**Theorem.** For every such $K,\mu$ and every $s=s_n>0$ with $s\to0$, $ns/(\log n)^{d-2}\to\infty$, in either sampling model,
$$
 \frac{\log\mathbb P(U_n>s)}{ns}\longrightarrow -1. \tag{1}
$$
For general $K,\mu$, define the deterministic finite-threshold cost
$
 I(s)=\inf\{\mu(\partial K\setminus P):P\subset K\text{ a nonempty compact convex set},\ V_{d-1}(K)-V_{d-1}(P)>s\}.
$
Then $I(s)\asymp s$ as $s\downarrow0$, and at the same thresholds
$
 \log\mathbb P(\Delta_{d-1}>s)\sim -n I(s). \tag{1a}
$
This is not an assertion that $I(s)/s$ has a limit for arbitrary $K,\mu$.

In addition, suppose $K$ is simple and each $g_H$ lies above the piecewise affine interpolation of its vertex values for some common face-compatible vertex triangulation of $K$. This is automatic for facetwise concave densities, in particular constant or affine wall by wall. Set
$$
 \rho=\max_{v\in\operatorname{vert}K}\ 
      \max_{\substack{a_H\ge0\ (H\ni v)\\ \sum a_H=1}}
   \frac{\sum_{H\ni v}a_H-\left|\sum_{H\ni v}a_H\nu_H\right|}
        {2\sum_{H\ni v}g_H(v)a_H}.
 \tag{2}
$$
Then $\rho>0$, $I(s)/s\to\rho^{-1}$ and, at the same thresholds,
$$
             \frac{\log\mathbb P(\Delta_{d-1}>s)}{ns}
                   \longrightarrow -\rho^{-1}. \tag{3}
$$
For uniform surface sampling, $\rho=\tfrac12\mathcal H^{d-1}(\partial K)\max_v[1-\operatorname{dist}(0,\operatorname{conv}\{\nu_H:H\ni v\})]$. The assertion is a large-loss result, not a rate function at the typical logarithmic scale. The surface companion gives $\Delta_{d-1}\sim m(\log n)^{d-2}/n$ in probability with $m>0$ (centered standard deviation of smaller order), so the constant rate in (3) cannot simply continue to thresholds below that typical scale.

## 1. Sharp wall-mass vacancy estimate

A supporting wall meets the hull precisely in the hull of its own sampled points. Its relatively open missing region is a union of relatively open affine half-space caps in the wall, each devoid of sample points there, by strict separation from that hull. If there are no samples on the wall, allow the whole wall as a cap. Triangulate each wall into a fixed finite collection of $m$-simplices, $m=d-1\ge2$. For one such simplex $T$ and each of its vertices $v$, use barycentric coordinates $(x_1,\ldots,x_m)$ at $v$ given by $x_i\ge0$, $\sum x_i\le1$. Restrict caps to $T$ and group them by a vertex maximizing their defining affine functional on $T$, with deterministic tie breaking. Each group is a single coordinatewise downset $A$ in the nonnegative orthant: its individual caps are $\sum_i c_i x_i<b$ with all $c_i\ge0$ on $T$, and the coordinate simplex itself is a downset. The union over these groups and walls is the missing region, up to fixed null boundaries.

Fix $\epsilon\in(0,1)$, $q=1+\epsilon$, and $\eta=n^{-2}$. Grid the interval $[\eta,1]$ multiplicatively with maximum ratio $q$ and $L=O_\epsilon(\log n)$ intervals, shortened at the top if necessary. Approximate each $A$ inside by the union of open boxes whose upper corner belongs to $A$. The box indices are a downset of $[L]^m$. If $x\in A$ with all coordinates at least $q\eta$, the box containing $x/q$ has upper corner at most $x$ coordinatewise and is chosen (grid boundaries are null). Thus the Euclidean $m$-volume lost, in the affine chart with its constant Jacobian, is at most $C\epsilon |A|+C\eta$. With bounded positive densities the lost $\mu$-mass is at most $C'\epsilon\mu(A)+C'\eta$; no monotonicity of the density is needed. There are finitely many groups, each contained in the missing region, so their inner boxes form a union $E$ with
$$
                 \mu(E)\ge(1-C\epsilon)U_n-C\eta.
 \tag{4}
$$
All boxes in $E$ are vacant and are on the given walls. For $m=2$, the downsets of the square grid have at most $\binom{2L}{L}\le4^L$ patterns by a monotone staircase. For $m>2$, fix the first $m-2$ indices and count each two-dimensional slice separately, dropping their mutual constraints. The count is at most $4^{L^{m-1}}$. The total number of possible $E$ is therefore at most $\exp[O_\epsilon((\log n)^{d-2})]$, also when $d=3$.

The vacancy probability of a fixed $E$ is $\exp[-n\mu(E)]$ for Poisson size and at most that for fixed size. The union bound and (4), followed by $\epsilon\downarrow0$, prove the upper rate $-1$. For the reverse rate, cut a small relatively open cap from any one wall, with $\mu$-mass $(1+\delta)s$. Such a mass can be obtained by a continuous variation of a cutting level along a generic direction on the wall, since the density is bounded and positive. Its vacancy ensures $U_n>s$: samples on the wall all belong to the complementary closed half-space, so their convex hull does too. The log vacancy divided by $ns$ tends to $-(1+\delta)$ in either model. Let $\delta\downarrow0$, proving (1).

## 2. Exact finite-threshold cost for general polytopes

For any full-dimensional compact convex set $P\subset K$, subtract the identical shared part of the two boundaries. The replacement area on $\partial P\setminus\partial K$ is nonnegative, so with $g_{\min}=\inf_{H,x}g_H(x)>0$,
$
  V_{d-1}(K)-V_{d-1}(P)\le \frac{\mu(\partial K\setminus P)}{2g_{\min}}.
$
For small wall cost, the Hausdorff–homothetic argument in §3 below implies full dimension. Sets with wall cost bounded away from zero do not affect a lower bound proportional to $s$ as $s\downarrow0$. This gives $I(s)\ge2g_{\min}s$ for all sufficiently small $s$. For the reverse order, truncate any vertex along a fixed positive linear functional on its tangent cone at a small level $h$. The removed patches on all incident walls have strictly positive areas $b_H h^{d-1}$. The replacement area is $|\sum_H b_H\nu_H|h^{d-1}$ by the constant-vector flux identity on the cap. The decrease of $V_{d-1}$ is thus a strictly positive constant times $h^{d-1}$, by strictness of the triangle inequality for distinct normals of positive weights. The missing mass is comparable to $h^{d-1}$, proving $I(s)\le C s$ for small $s$.

Outside an event of probability $O(e^{-cn})$ the sampled hull is full-dimensional: one can require occupancy of fixed positive-mass relative neighborhoods whose representatives span. On this event $\Delta_{d-1}>s$ implies $U_n\ge I(s)$, so the grid bound of §1 at cost $I(s)$ proves the upper part of (1a) (no threshold needs to be attained). For the lower part choose a compact convex $P\subset K$ with $\Delta_{d-1}(P)>s$ and missing mass at most $(1+\delta)I(s)$. Vacancy of $\partial K\setminus P$ forces $Q_n\subset P$, and $V_{d-1}$ is monotone under convex inclusion (the Cauchy projection formula). The probability of that vacancy has logarithm at least $-(1+\delta+o(1))n I(s)$ in either model, since $I(s)=O(s)\to0$. Then send $\delta\downarrow0$.

## 3. A deterministic flux upper bound

The bound in this section holds without simplicity, assuming the density interpolation inequality in the theorem. Fix a vertex $v$. By (2), for all nonnegative $a_H$,
$$
 \left|\sum_{H\ni v}a_H\nu_H\right|
       \ge\sum_{H\ni v} a_H(1-2\rho g_H(v)).
 \tag{5}
$$
There is a vector $z_v$ of norm at most one with
$z_v\cdot\nu_H\ge 1-2\rho g_H(v)$ for all $H\ni v$. To see this, take the image of the unit ball under $z\mapsto(z\cdot\nu_H)_H$. If it missed the closed orthant of vectors coordinatewise at least $(1-2\rho g_H(v))_H$, strict finite-dimensional separation gives a normal with all coordinates nonnegative and contradicts (5).

Use the given face-compatible vertex triangulation of $K$ (for concave densities any such triangulation works, for example a pulling triangulation) and linearly interpolate the $z_v$ on simplices to get a Lipschitz vector field $z$. Its norm is at most one. On a facet $H$, barycentric coefficients of that facet's triangulation and the assumed majorization give $z(x)\cdot\nu_H\ge1-2\rho g_H(x)$ there. On any full-dimensional compact convex set $Q\subset K$ write $A$ for missing old-wall surface area and $B$ for replacement surface area on $\partial Q\setminus\partial K$. Shared portions have identical outward normals almost everywhere. Apply the divergence theorem on their bounded convex Lipschitz interiors and subtract their common boundary contributions. Since $z\cdot\nu_Q\le1$,
$$
 A-2\rho\,\mu(\partial K\setminus Q)
    \le B+\|\operatorname{div}z\|_\infty\,\operatorname{Vol}_d(K\setminus Q).
$$
Consequently with a finite constant $C=C(K,\mu)$,
$$
             V_{d-1}(K)-V_{d-1}(Q)
             \le \rho\,\mu(\partial K\setminus Q)+C\operatorname{Vol}_d(K\setminus Q).
 \tag{6}
$$
The volume error is lower order uniformly at small wall cost. Indeed, writing $U=\mu(\partial K\setminus Q)$ and $\tau=d_H(K,Q)$, the convex function $\operatorname{dist}(\cdot,Q)$ takes its maximum on $K$ at a vertex. The boundary ball of radius $\tau/2$ at such a vertex is missed and has $\mu$-mass $\gtrsim\tau^{d-1}$ for small $\tau$, by the fixed conical geometry and positive density. The same with a fixed radius handles the implication $U\to0\Rightarrow\tau\to0$. Consequently $\tau\le C U^{1/(d-1)}$ for small $U$. Put an interior ball of radius $r>0$ about the origin. The support function inequality $h_Q\ge h_K-\tau$ implies $(1-\tau/r)K\subset Q$, forcing full dimension for small $U$. In radial integration over $y\in\partial K$, the missing radial segments are supported only on the missing part of the old boundary, and their multiplicative radial thickness is $\le\tau/r$. Specifically if $\lambda(y)\in[1-\tau/r,1]$ is the longest radial factor with $\lambda(y)y\in Q$, then
$
 \operatorname{Vol}_d(K\setminus Q)
 =d^{-1}\sum_H h_H\int_H (1-\lambda(y)^d)\,dy
 \le C\tau U\le C' U^{d/(d-1)},
$
with $h_H$ the support distance at the origin. Inserting in (6) gives $\Delta_{d-1}(Q)\le \rho U+O(U^{d/(d-1)})$ uniformly as $U\to0$. Since $I(s)=O(s)$, this implies $\liminf_{s\downarrow0} I(s)/s\ge\rho^{-1}$.

## 4. Sharp lower bound at a simple vertex

Choose a maximizing vertex in (2) and approximate a maximizing $a$ by strictly positive coordinates. Distinct unit normals exist there, so positive weights on at least two yield a positive numerator and $\rho>0$. If the vertex is simple, put $e_1,\ldots,e_d$ along its linearly independent generating rays and index walls so $H_i$ omits $e_i$. For fixed positive $\alpha_i$, cut its tangent cone along $\sum_i\alpha_i t_i<h$ in coordinates $x=v+\sum_i t_i e_i$, $t_i\ge0$. For small $h$ this is exactly a cut from $K$. Its old-wall areas are $h^{d-1}b_i$, where
$$
 b_i=\frac{\left|\bigwedge_{j\ne i} e_j\right|}{(d-1)!}
           \prod_{j\ne i}\alpha_j^{-1}.
$$
Thus the ratios $b_i$ are proportional to $\alpha_i\left|\bigwedge_{j\ne i}e_j\right|$, and attain every strictly positive vector of ratios. Use the approximating $a$ in this manner. The missing $\mu$-mass is $h^{d-1}(\sum_i g_{H_i}(v)b_i+o(1))$ by continuity. The replacement top face has area $h^{d-1}|\sum_i b_i\nu_{H_i}|$ by the constant-vector flux identity on the cap. The decrease of $V_{d-1}$ is therefore exactly $h^{d-1}(\sum_i b_i-|\sum_i b_i\nu_{H_i}|)/2$.

Choose $h=h(s)$ so that this last quantity equals $(1+\delta)s$. The truncated body is feasible for $I(s)$ and its missing mass divided by $s$ tends to $(1+\delta)$ times the inverse ratio in (2) for $b$. Let $\delta\downarrow0$ and let the positive approximate ratios approach the optimum. This proves $I(s)/s\to\rho^{-1}$, hence (3) by (1a). For nonsimple vertices the flux bound still holds, but general attainment of the favorable area ratios by small cuts is not used or claimed. For arbitrary nonconcave densities (1) is unchanged, and the simple-vertex lower bound on probability still applies using (2); sharpness of that particular constant need not follow from the flux interpolation.

**Relation to prior work.** [Reitzner–Schütt–Werner](https://arxiv.org/abs/1911.05917) study boundary sampling for simple polytopes, deriving face expectations and the ordinary-volume mean; their results do not give this surface-area tail. [Bárány et al., *Random polytopes and the wet part for arbitrary probability distributions*](https://ahl.centre-mersenne.org/articles/10.5802/ahl.44/) relate missing-mass expectations to wet parts; the grid argument here gives the rate constant for this specific wall-supported law. The [surface fluctuation companion](random-polytope-wall-surface.md) handles the Gaussian scale; the [deviation companion](random-polytope-wall-deviations.md) handles the other intrinsic volumes, but does not contain (3).