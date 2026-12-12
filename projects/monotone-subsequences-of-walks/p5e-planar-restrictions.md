# A strict upper bound for monotone restrictions of planar Brownian motion

**Proposed theorem.** For some absolute $\eta>0$, almost surely every set $E\subset[0,1]$ on which standard planar Brownian motion is coordinatewise nondecreasing satisfies
$$
 \overline{\dim}_{\rm M} E\le \tfrac12-\eta.
$$
The one-coordinate upper bound $1/2$ follows from [Balka and Peres, Theorem 1.2](https://arxiv.org/abs/1406.2789) and, for upper Minkowski dimension, [Angel, Balka, Máthé and Peres, Corollary 1.4](https://arxiv.org/abs/1504.04789). Their Questions 1.10 and 1.8 respectively ask for the optimal dimension. We give no useful numerical value for the improvement.

Rotate the coordinates to $X=(B_1+B_2)/\sqrt2$ and $Y=(B_1-B_2)/\sqrt2$, again independent standard Brownian motions. On $E$, $X$ is nondecreasing and $Y=f(X)$ for a $1$-Lipschitz function extended to the whole line. We may close $E$ by continuity. The argument works simultaneously for every such $E$.

The proof uses the fact that Brownian motion cannot visit an entire straight segment in order. Many occupied children of a time interval then force either a gap or a bend in the spatial graph at a comparable scale. Both events cost dimension when they recur at positive frequency. To get independence across time scales we use the pieces of the parent interval lying **outside** a particular child.

## 1. Two path estimates

**Ordered segments.** Almost surely no segment of positive horizontal length and slope in $[-1,1]$ is traced in order, even allowing skipped times. For precision, for each fixed $a>0$ the path cannot meet arbitrarily accurate ordered approximations to such a segment of horizontal length $a$. An approximation of tolerance $\epsilon$ means an ordered list of times with values within Euclidean distance $\epsilon$ of successive points on the segment, including both ends and with horizontal mesh at most $\epsilon$.

To see this, restrict to paths in a fixed box $[-H,H]^2$. Divide a proposed segment into $k$ equal horizontal steps. For sufficiently small tolerance, ordered visits occur to the $k+1$ disks of radius $a/(10k)$ about a discretization of these targets, where rounding the two endpoints to a grid of mesh $a/(100k)$ suffices. There are $O_{H,a}(k^4)$ choices. The centers are at least $a/(2k)$ apart successively. On the box event, after entering one disk the chance to reach the next before exiting a disk of fixed large radius about the next center is at most $1-c_{H,a}/\log k$ by the logarithmic hitting formula in an annulus. More precisely, apply this unconditional estimate at the successive first hits, killing the process on leaving the box, which lies inside each large disk. The strong Markov property gives a union bound
$$
 O_{H,a}(k^4)(1-c_{H,a}/\log k)^k=o(1).
$$
Let $H$ run through the integers. In particular for fixed $a$ the probability of such an approximation tends to zero with the tolerance. One may require at most $O(a/\epsilon+1)$ witnesses by subsampling and increasing the tolerance by a constant factor. Alternatively the existence events with any finite length are countable unions of closed witness conditions by compactness, bounding the endpoints on each box.

**Visits.** Divide a unit time interval into $R^2$ equal cells. Except with probability $O_A(R^{-A})$, every spatial square of side $1/R$ meets the path in at most $C_A(1+\log R)^3$ distinct cells. Indeed, rescale to unit time cells and unit squares over $R^2$ units of time. With the stated error the path stays within $[-R^2,R^2]^2$ and oscillates by at most $C_A\sqrt{\log R}$ on each unit cell, by reflection. For each integer grid square enlarge it by this oscillation allowance. The expected number of integer-time visits, uniformly over starting points, is at most
$$
 1+\sum_{j=1}^{R^2}\min(1,C'_A\log R/j)=O_A((1+\log R)^2)
$$
by the planar density. Stop after groups of twice this bound rounded up. The Markov property gives a geometric tail in groups, so $O_A(1+\log R)$ groups suffice after a union bound over the grid. An arbitrary square meets at most four grid squares apart from boundaries, which can be handled by allowing nine. The same estimate holds for any initial portion consisting of whole cells, by extending the Brownian path.

## 2. Most scales on every time lineage are regular

Fix a sufficiently large power of two $R$, put $q=R^2$, and use the $q$-adic tree of time cells. A level $j$ cell has time length $R^{-2j}$. Normalize its Brownian increments by multiplying by $R^j$. Given one designated child, the other children form two intervals, called the left and right pieces. Use only increments within each piece, ignoring empty pieces.

A test fails if either piece has a square of side $1/R$ hit in more than $R^{1/2}/10$ children, or admits an ordered approximation from §1 with $a=1/(2R)$ and tolerance $\epsilon$. Choose $R$ large first and then $\epsilon>0$ small enough so that failure probability is at most $R^{-100}$ for any fixed choice of child. Both estimates apply to pieces of length at most one by translation and extension. The tests are translation invariant separately for the two pieces.

For a fixed level $n$ cell follow its ancestors, designating each next child. At the $n$ tests the used increments lie on disjoint time interiors. Independence, a union bound over $q^n$ lineages and Borel–Cantelli show that eventually every lineage has at most $n/20$ failures, since
$$
 q^n 2^n R^{-100n/20}
$$
is summable. We also claim that eventually every such lineage has normalized parent oscillation at most a fixed $C_R$ at all but $n/20$ levels. Let $U_j$ be the sum of the normalized diameters of the two pieces at level $j<n$, and $U_n$ the normalized diameter of the final cell. These are independent with uniformly bounded exponential moments at parameter one by reflection. The normalized diameter $V_j$ of the whole level $j$ interval is at most $U_j+R^{-1}V_{j+1}$, with $V_n=U_n$. Therefore $\sum V_j\le2\sum U_j$. Exponential Markov and the same union bound give $\sum V_j\le C_R n/20$ eventually for every lineage on taking $C_R$ sufficiently large. Call the levels satisfying both requirements regular.

## 3. Spatial cost of a bend or a gap

Use dyadic intervals on the real line. For a closed set $S$ and a $1$-Lipschitz function $f$, call an interval $I$ bad if either its interior contains an open interval of length $\delta |I|$ disjoint from $S$, or the oscillation of $f$ from the affine interpolant of its endpoints exceeds $\delta |I|$ somewhere on $I$. Here $\delta>0$ is fixed and small. The following counting fact holds for each dyadic root, also for translated dyadic grids.

For each $\alpha>0$ there is $\kappa>0$ depending only on $\delta,\alpha$ such that at depth $l$ the number of descendants containing points of $S$ with at least $\alpha l$ bad ancestors is $O_{\delta,\alpha}(2^{(1-\kappa)l})$. Use half-open cells for assigning points, with closed endpoints for interpolation.

Here are details. Put $s_I$ equal to the secant slope of $f$ on $I$ and $w_I=2-s_I^2\in[1,2]$. Over the $2^h$ equal descendants $D$ at fixed depth $h$, the slopes average to $s_I$. Thus the mean of $w_D$ equals $w_I$ minus the variance of the slopes. Choose $2^{-h}<\delta/8$. A gap removes at least one descendant entirely. In the bend case some subdivision endpoint has deviation at least $\delta|I|/2$ by Lipschitz continuity. Summing slope differences up to that endpoint and applying Cauchy–Schwarz gives variance at least $\delta^2/4$. Consequently
$$
 2^{-h}\sum_{D:\ D\cap S\ne\varnothing} w_D
 \le w_I(1-c_\delta)^{\mathbf1_{\{I\ {\rm bad}\}}}
$$
for some $c_\delta>0$. Iterate this inequality separately for each residue of the depth modulo $h$, weighting surviving paths by $(1-c_\delta)^{-1}$ for every bad parent in that residue. The normalized total weighted mass stays at most two, allowing all subdivisions at the initial and final incomplete steps. Some residue captures at least $\alpha l/h-O(1)$ bad parents. Summing the resulting exponential bounds over residues proves the fact.

## 4. Joining the counts

Take $S=X(E)$. Call a time parent large if at least $R^{1/2}$ children meet $E$. Use a consistent endpoint convention for assigning times to cells, allowing the last endpoint in the last cell. The number of occupied level $n$ cells with fewer than $n/5$ large ancestors is at most
$$
 2^n(R^2)^{n/5}(R^{1/2})^{4n/5}=2^n R^{4n/5}.
$$
Indeed prescribe the set of large levels, bounding the branching at each level accordingly. Every remaining occupied cell has at least $n/10$ large regular ancestors for all sufficiently large $n$.

Fix a time $t$ of $E$ in such a cell. In each large regular parent at level $j$, the left or right piece away from the child containing $t$ meets $E$ in at least $(R^{1/2}-1)/2$ children. By the visits test and $Y=f(X)$ the $X$-span there is greater than $R^{-j}/R$, since a smaller span fits in one square of the test size. Choose two of its times with at least that separation. Throughout the parent the $X$-range lies within $C_R R^{-j}$ of $X(t)$.

In the ordinary dyadic grid and the grid translated by $1/3$, consider scales $L R^{-j}$ for a fixed power of two $L>12C_R$. Once these lengths are at most one, the boundaries of the two grids at that scale are separated by at least one third of the length. Thus one of the two intervals containing $X(t)$ contains the whole parent range in its interior. That spatial interval must be bad for a fixed sufficiently small $\delta>0$. Indeed otherwise every subinterval of length $\delta L R^{-j}$ inside the two chosen $X$-values meets $S$, and the graph is within $\delta L R^{-j}$ vertically of its secant line on the spatial interval. Every intermediate projected value of $S$ is realized in the same time piece by monotonicity. Taking targets along the central subsegment of horizontal length $R^{-j}/(2R)$ and choosing successive witnesses from disjoint small intervals would give the forbidden ordered approximation after rescaling. Explicitly one can take equally spaced targets with normalized spacing between $3\delta L$ and $6\delta L$, and witnesses within $\delta L$ horizontally, giving error at most $3\delta L$. Take $6\delta L<\epsilon$ and $20\delta L<1/(2R)$.

At least $n/20-O_R(1)$ of these bad intervals belong to the same grid at distinct depths. The counting fact at depth $l=n\log_2 R$ from unit roots, with $\alpha=1/(25\log_2 R)$, bounds the number of possible spatial cells of length $R^{-n}$ by $O(R^{(1-\kappa)n})$. Only a path-dependent finite number of unit roots is needed since the path is bounded. The portion of the graph above each such cell fits in a square of side $R^{-n}$. The visits estimate of §1 with parameter $R^n$ and Borel–Cantelli thus charge at most $O_R(n^3)$ level $n$ time cells per spatial cell.

Together the two counts give a uniform bound $O(R^{(1-\kappa')n})$ for some $\kappa'>0$ on occupied time cells, with an almost surely finite path-dependent constant. Their lengths are $R^{-2n}$, proving the claimed strict dimension bound.

## General cones

In the rotated planar argument one may replace the Lipschitz constant one by any fixed $M\ge1$. In §1 cover slopes in $[-M,M]$ by the same endpoint rounding. In §3 use $2M^2-s_I^2$ and choose $2^{-h}<\delta/(8M)$. In §4 replace the visits test by squares of side $M/R$ (a fixed number of the former squares suffice, increasing $R$ as necessary). The witness errors in the last approximation are at most $(M+2)\delta L$, so decrease $\delta$ correspondingly. The final graph cover costs only a constant factor more.

Let $K$ be a fixed closed convex pointed cone of nonempty interior in dimension $d\ge2$ and let $\Sigma$ be positive definite. Whiten the Brownian motion, transforming the cone to $\Sigma^{-1/2}K$. Project onto an orthonormal pair with first direction strictly positive on the transformed cone away from zero. By compactness on the spherical section this coordinate dominates a positive multiple of the norm of every cone increment. The planar projection is standard Brownian motion, with the second coordinate on any ordered set a Lipschitz function of the nondecreasing first coordinate. We conclude that $\gamma_K(\Sigma)<1/2$ for the [common exponent](p5d-fixed-covariance.md), with a gap allowed to depend on the cone and covariance. Together with the [greedy improvement](supporting/walks/wedge.md) this gives a strict interval for each fixed cone. See the [priority notes](supporting/walks/PRIOR.md).
