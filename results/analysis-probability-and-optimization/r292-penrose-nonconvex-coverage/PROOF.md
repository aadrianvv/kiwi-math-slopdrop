# Random coverage of nonconvex polytopes: translated tangent cones

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r292.md)

Proposed proof. The review is internal, not peer review or formal verification.

M. D. Penrose, [*Random Euclidean coverage from within*](https://link.springer.com/article/10.1007/s00440-022-01182-5), §4 immediately before Theorem 4.2, conjectures that convexity can be omitted from his polytopal coverage strong law. Under the usual polyhedral interpretation this is **false**, already for uniform samples, a connected four-dimensional polytope and single coverage. We give a replacement strong law with the same density and multiplicity hypotheses. The difference is between the volume seen from the cone apex and the minimum volume seen from a translated center in the cone.

The binomial shortage rates, packing and covering principles, and stratified maximum are those of Penrose’s Lemmas 5.1, 6.1–6.3 and convex Theorem 4.2. The new ingredient is the translated-cone local mass formula, including a uniform finite net construction for the nonconvex setting.

We refer to the conjecture in the published article, not to a counterexample to its convex theorem. The journal version explicitly assumes convexity in all dimensions; see also Remark 4.8. The [preprint, v3](https://arxiv.org/pdf/2101.06306v3#page=10) has different wording, explicitly posing the extension in dimensions $d\ge4$. Its Theorem 4.2 and Corollary 4.4 use the unmodified formula also in dimension three without requiring convexity. The example in §2 with $k_n\sim\log n$ exhibits the difference.

## 1. Statement

Let $A\subset\mathbb R^d$ be a nonempty finite union of compact full-dimensional convex polytopes. It may in particular be a connected polyhedral domain. Take iid points $X_1,X_2,\ldots$ with probability density $f$ on $A$ such that $f|_A$ is continuous at each boundary point. Write $R_{n,k}$ for the least radius such that every point of $A$ lies in at least $k$ of the closed balls of that radius about $X_1,\ldots,X_n$. Let
$$
k_n\in\mathbb N,\qquad k_n/n\to0,\qquad
k_n/\log n\to\beta\in[0,\infty].
$$
Here $k_n$ is positive; no monotonicity of $k_n$ is assumed.

Use the finite arrangement of all facet hyperplanes of the constituent polytopes. The relatively open cells in $\partial A$ will be called boundary strata $\phi$, of dimension $D_\phi$. For all $y\in\phi$ the same closed cone $K_\phi$ describes $A$ in a neighborhood of $y$: locally $A=y+K_\phi$. Indeed, keep only the constituent polytopes containing $y$ and only their inequalities active at $y$. This is a union of full-dimensional convex polyhedral cones, constant along the cell. Whole arrangement cells belong to the boundary or are disjoint from it, by this same description.

Write $\omega_d=|B(0,1)|$ for Euclidean unit ball volume. Put
$$
f_0=\operatorname{ess\,inf}_A f,\qquad
f_\phi=\inf_{y\in\phi}f(y),\qquad
m_\phi=\inf_{w\in K_\phi}|K_\phi\cap B(w,1)|.
\tag{1}
$$
In a convex cone $K$, $w+(K\cap B(0,1))\subset K\cap B(w,1)$ for $w\in K$. Thus $m_\phi$ is positive, by applying this to a constituent cone containing $w$ and taking the minimum over finitely many cones. For a convex tangent cone it equals the ordinary angular volume $\rho_\phi=|K_\phi\cap B(0,1)|$. Add an interior index $0$ with $D_0=d$ and $m_0=\omega_d$.

For finite $\beta$ let $\widehat H_\beta(u)$ be the unique $y\ge\beta$ with
$$
I_\beta(y):=y-\beta+\beta\log(\beta/y)=u,
$$
where $I_0(y)=y$. This is the notation of Penrose, §4.

**Theorem.** Almost surely, with the maxima over the boundary strata and the interior index,
$$
\begin{aligned}
\frac{n R_{n,k_n}^{\,d}}{\log n}
 &\longrightarrow
 M=\max_{\phi}\frac{\widehat H_\beta(D_\phi/d)}{f_\phi m_\phi}
 &&(\beta<\infty),\\
\frac{n R_{n,k_n}^{\,d}}{k_n}
 &\longrightarrow
 M_\infty=\max_{\phi}\frac1{f_\phi m_\phi}
 &&(\beta=\infty).
\end{aligned}
\tag{2}
$$
If $f_0=0$ both right sides are interpreted as infinite, already from the interior index. Otherwise all boundary values are at least $f_0$, by continuity and positive local volume. For convex $A$ this recovers the original formula. Refining a boundary face into cells does not alter its contribution if the tangent cone is constant on the face's relative interior: cells of full face dimension are dense there, $f$ is continuous there and the numerator increases with dimension.

## 2. A concrete failure of the unmodified formula

In $\mathbb R^4$ with coordinates $(x,y,z,u)$ set $\eta=10^{-9}$ and take the union
$$
\begin{split}
A_-&=\{0\le z\le1,\ -z\le x\le0,\ |y|\le z,\ 0\le u\le1\},\\
A_+&=\{0\le z\le1,\ 0\le x\le z,\ |y|\le\eta z,\ 0\le u\le1\}.
\end{split}
$$
This is the product of an interval and the solid pyramid over the simple polygon formed by joining the rectangles $[-1,0]\times[-1,1]$ and $[0,1]\times[-\eta,\eta]$. Its interior is connected and its closure is a polyhedral ball. Take the uniform density, writing $V=|A|$, and $k_n=1$.

Every ordinary local angular volume is at least $h^4$ with $h=1/16$, independently of $\eta$. Here are explicit boxes of allowed tangent displacements. At $z>0$ use the constituent $A_-$ if $x\le0$ and $A_+$ otherwise. Choose the $z$-displacement in $[-2h,-h]$ and the $u$-displacement in an inward interval of magnitudes $[h,2h]$. In each of $x,y$ at most one defining bound of the chosen constituent is active. Use displacements of magnitude $[2h,3h]$ directed inward for that bound (either sign if none is active). These satisfy the active linear inequalities since the slopes of the bounds in $z$ have magnitude at most one. At $z=0$ use $A_-$, with displacements in $[3h,4h]$ for $z$, $[-2h,-h]$ for $x$, $[h,2h]$ for $y$, and as before for $u$. Each box is inside the unit ball.

On the one-dimensional stratum $x=y=z=0$, $0<u<1$, consider instead $w=(2,0,3,0)$ in the tangent cone. The entire unit ball about $w$ has positive $x$ and $z\le4$; in the cone its points must therefore satisfy $|y|\le4\eta$. The intersection volume is at most $8\eta\omega_3$. Thus (2) gives a limit at least
$$
\frac{V}{32\eta\omega_3}>\frac{V}{h^4},
$$
whereas the unmodified formula gives at most $V/h^4$ because $\widehat H_0(D/4)=D/4\le1$.

For a direct refutation independent of (2), put $r^4=2V\log n/(h^4 n)$. Center balls at $(2r,0,3r,u)$ with $u\in[1/4,3/4]$ spaced $3r$ apart. There are $\asymp 1/r$ disjoint tests, each of probability mass at most $8\eta\omega_3 r^4/V$. The expected number empty is at least
$$
c_0 r^{-1} n^{-16\eta\omega_3/h^4+o(1)},
$$
for a constant $c_0>0$. This diverges since $16\eta\omega_3/h^4<1/4$. For disjoint tests of masses $p,q$, the joint emptiness probability $(1-p-q)^n$ is at most the product. Thus the variance of the number empty is at most its expectation, and with probability tending to one $R_{n,1}>r$. Even convergence in probability to the conjectured constant is impossible.

For positive logarithmic multiplicity there is also a three-dimensional counterexample. Drop the $u$ coordinate and take $k_n=\lceil\log n\rceil$ for $n\ge2$, so $\beta=1$. The same displacement boxes, now with the $u$ interval omitted, give every angular volume at least $h^3$. The apex stratum has dimension zero and its translated intersection has volume at most $8\eta\pi$, by projecting the unit ball onto the $(x,z)$-plane. Its contribution to (2) is therefore at least $|A|/(8\eta\pi)$, since $\widehat H_1(0)=1$. This strictly exceeds the angular formula's upper bound $4|A|/h^3$ (indeed $I_1(4)>1$). The four-dimensional example above is the one that works for single coverage.

For an ordinary simple polygon the angular formula *does* suffice. At a convex vertex its cone is convex. At a reentrant vertex the cone is a union of two closed half-planes through the apex. A translate of one of their half-disks fits at every center in the cone, and centers far inside one bounding ray realize a half-disk. Hence $m_\phi=\pi/2$ at that vertex. Its term is dominated by that of an adjacent open edge, because boundary continuity gives $f_{\rm edge}\le f(\text{vertex})$ and $\widehat H_\beta(1/2)\ge\widehat H_\beta(0)$. The angular vertex term, using $\rho_\phi\ge m_\phi$, is also dominated. This argument includes $\beta=\infty$ and does not assume convexity of the polygon.

## 3. Geometry for the general law

Write $\mu=f\,dx$ and $\alpha_\phi=f_\phi m_\phi$. We use two consequences of (1). For each fixed $\xi>0$, all sufficiently small $r>0$ have the following properties.

* The points of $A$ can be assigned indices $\phi$ such that each class admits an internal $\xi r$-net of size $O_\xi(r^{-D_\phi})$, and every $x$ in its class satisfies
$$
\mu(B(x,s))\ge (\alpha_\phi-\xi)s^d
\qquad(0<s\le r).
\tag{3}
$$
* For each index $\phi$ there are $\gtrsim_\xi r^{-D_\phi}$ centers in $A$ at mutual distances greater than $2r$, each satisfying
$$
\mu(B(x,r))\le(\alpha_\phi+\xi)r^d .
\tag{4}
$$
Constants may depend on the fixed space, density and dimension. A zero-dimensional lower bound here means at least one test.

To see (3), take the finite collection of $J$ hyperplanes in the arrangement. Uniformly for each subcollection with nonempty intersection, distance to that intersection is at most a fixed constant $C\ge1$ times the largest individual distance. Indeed, after translation this follows by inverting the linear map of unit normals on the orthogonal complement of its kernel and taking the maximum over finitely many subcollections. For subcollections with empty intersection the maximum individual distance has strictly positive minimum on $A$ by compactness.

Fix $L>2C+2$. Of the $J+1$ intervals $(L^i r,L^{i+1}r]$, $0\le i\le J$, at least one contains no distance from $x$ to an arrangement hyperplane. Put $a=L^i r$ for that interval. The hyperplanes at distance at most $a$ have a common intersection for sufficiently small $r$, uniformly in $x$ by the preceding paragraph. Let $y$ be the orthogonal projection of $x$ onto it, taking $y=x$ if there are none. Then $\|x-y\|\le Ca$, and all other hyperplanes have unchanged strict signs between $y$ and every point of $B(x,r)$. Thus $y\in A$: each constituent containing $x$ still contains $y$. On $B(x,r)$, membership in $A$ is exactly membership in $y+K$, where $K$ is the tangent cone at $y$, since a constituent failing an inequality at $y$ fails it throughout that ball and the others have only their active constraints to check.

If $y$ is interior use index 0; then $B(x,r)\subset A$. Otherwise let $\phi$ be the stratum of $y$. For $s\le r$, $(x-y)/s\in K_\phi$ and hence
$$
|A\cap B(x,s)|\ge s^d m_\phi .
$$
Throughout this intersection $f\ge f_\phi-o(1)$ uniformly: continuity at the points of the compact boundary ensures $|f(z)-f(y)|\to0$ uniformly for $y\in\partial A$, $z\in A$, $\|z-y\|\to0$, by a subsequence argument. This proves (3). The assigned points lie within $CL^Jr$ of the corresponding bounded stratum, hence can be covered by $O_\xi(r^{-D_\phi})$ sets of diameter $\xi r$ by a grid parallel and perpendicular to its affine hull. Taking a representative of the assigned class wherever nonempty gives the stated net. The interior index needs only the ambient grid.

For (4) at a boundary stratum, choose a fixed $w\in K_\phi$ with $|K_\phi\cap B(w,1)|$ arbitrarily close to $m_\phi$, and a small compact patch of positive relative volume within $\phi$ where $f$ is arbitrarily close to $f_\phi$. In dimension zero use the point itself. On this patch the local cone descriptions have a uniform neighborhood radius, since the nonactive hyperplanes are uniformly separated from the patch. Centers $x=y+r w$ with $y$ in the patch belong to $A$ and have intersection volumes exactly $r^d|K_\phi\cap B(w,1)|$ for small $r$. Boundary continuity gives (4) by taking the two approximations sufficiently close. A separated grid in the patch suffices. For index 0, by the Lebesgue differentiation theorem, on a set of positive volume in the interior the averages on radius-$r$ balls converge to values below $f_0+\xi/(2\omega_d)$. For every sufficiently small $r$ the subset with averages at most $f_0+\xi/\omega_d$ therefore has volume bounded below by a positive constant. A maximal $2r$-separated packing in it, with strict separation, has size $\gtrsim r^{-d}$.

## 4. Occupancy and the almost-sure bounds

First let $\beta<\infty$. Write $b_n=\log n$ and $r_n(c)=(c b_n/n)^{1/d}$ for a fixed $c>0$. We use elementary binomial tails. If the number of trials $N$ is comparable with $n$, the shortage threshold $k/b_n\to\beta$, and the success probability is $y b_n/N$ for fixed $y>\beta$, then
$$
\mathbb P(\operatorname{Bin}(N,y b_n/N)<k)
 =n^{-I_\beta(y)+o(1)}.
\tag{5}
$$
The upper bound follows by the exponential moment bound for the lower tail (for $\beta=0$ let the negative exponent tend to $-\infty$ after taking limits). For the lower bound take the mass at $k-1$ and apply Stirling if $\beta>0$, or the mass at zero if $\beta=0$. When $0<y<\beta$, the probability of at least $k$ successes is at most $n^{-\delta}$ for some $\delta>0$ by the upper-tail Chernoff bound. The corresponding one-sided estimates extend by monotonicity in the success probability.

For $c>M$ with $M$ finite, choose $s>1$ sufficiently close to 1 and $\xi\in(0,1)$ sufficiently small that
$$
c(1-\xi)^d(\alpha_\phi-\xi)/s
 >\widehat H_\beta(D_\phi/d)
$$
for all indices. Put $n_j=\lceil s^j\rceil$. Throughout the block $n_j\le n\le n_{j+1}$ it suffices to obtain coverage with the first $n_j$ points at radius $r=r_{n_{j+1}}(c)$ and multiplicity the maximum $k_n$ in that block. This maximum and the analogous minimum, divided by $\log n_j$, tend to $\beta$. Use (3) and test each net point at radius $(1-\xi)r$. For its class the mean count divided by $\log n_j$ is eventually at least a constant $y$ strictly above $\widehat H_\beta(D_\phi/d)$. Thus (5) and the net size give probability at most $O(n_j^{-\delta})$ for any shortage in the block, for some $\delta>0$, because $I_\beta(y)>D_\phi/d$. Coverage at net points with the contracted radius ensures coverage everywhere at radius $r$. The probabilities are summable over $j$, proving the almost-sure upper bound.

For $0<c<M$, choose one index with $c\alpha_\phi<\widehat H_\beta(D_\phi/d)$, using index 0 if $f_0=0$. Take $s>1$ close to 1 and $\xi>0$ small enough to preserve this strict inequality with $s c(\alpha_\phi+\xi)$ on the left. For the entire block test the first $n_{j+1}$ points at radius $r=r_{n_j}(c)$ and the minimum block multiplicity. A shortage then implies a shortage for every sample size in the block at its own radius and multiplicity. For the disjoint tests (4), the mean count divided by $\log n_j$ is eventually bounded above by a constant $y<\widehat H_\beta(D_\phi/d)$. When $D_\phi=0$, necessarily $\beta>0$ and $y$ can be chosen below $\beta$. Even one test then suffices by the summable upper-tail bound.

When $D_\phi>0$, take $\beta<y<\widehat H_\beta(D_\phi/d)$ still above the mean ratios. By (5) the expected number of shortages is at least $n_j^{D_\phi/d-I_\beta(y)+o(1)}$, a positive power. Their indicators have pairwise nonpositive covariances: given one count $m$ the other is binomial on $n_{j+1}-m$ trials with a fixed renormalized probability, so the conditional chance of the second shortage is increasing in $m$, while the first shortage indicator is decreasing. Thus the variance of the number of shortages is at most its mean. The probability of no shortage is bounded by the reciprocal mean, summable over $j$. Borel–Cantelli and countably many choices of $c$ prove the first limit, including divergence for $f_0=0$.

Finally let $\beta=\infty$ and set $r=(c k_n/n)^{1/d}$. For $c>M_\infty$, choose $\xi$ small enough in (3) to make all contracted net-point means at least $(1+\delta)k_n$ for a fixed $\delta>0$. There are $O(n)$ tests, each failing with probability at most $e^{-c' k_n}$. For $c<M_\infty$ choose one test from (4) with mean at most $(1-\delta)k_n$, so success has probability at most $e^{-c'' k_n}$. Both error bounds are summable since $k_n/\log n\to\infty$. This proves the second limit.
