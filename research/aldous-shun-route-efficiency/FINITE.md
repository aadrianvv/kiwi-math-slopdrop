# Finite optimization converges to the Poisson route-efficiency frontier

Research draft; not externally reviewed.

We prove the convergence proposed at (12) in [Aldous–Shun (2010), §5.2](https://arxiv.org/pdf/1003.3700#page=10), for an explicit family of bin widths. We use the notation, network convention and elementary constructions in [the main argument](PROOF.md). A finite network may use arbitrary Steiner vertices. Take $n$ iid uniform cities in a square of area $n$, form intervals of width $\delta_n$ partitioning the positive distance axis, and let $\widetilde R$ be the maximum, over nonempty bins, of the average relative route excess of the pairs in that bin. One can use the intervals centered at $j\delta_n$, $j\ge1$, as in (6) of Aldous–Shun, ignoring the initial half bin or keeping it. Let $\Xi_n(L)$ be the infimum of $\widetilde R$ among networks of length at most $nL$, with value $+\infty$ when infeasible.

**Theorem.** If $\delta_n\to0$ and $\sqrt n\,\delta_n^3\to\infty$ (for example $\delta_n=n^{-1/10}$), then for every $L>L_{\rm ST}$,
$$
\Xi_n(L)\ \xrightarrow{\mathbb P}\ R_{\rm opt}(L).
\tag{1}
$$
In particular the frontier in [the main theorem](PROOF.md) is not merely a formal relaxation of the finite optimization problem. This does not assert convergence or uniqueness of the optimizing networks themselves.

We count ordered pairs, which does not affect averages. All limits below are taken with fixed geometric cutoffs before those cutoffs are changed.

## 1. Counts in fixed distance bands

For bins $I$ meeting a fixed compact subinterval of $(0,\infty)$ put $m_I=\int_I2\pi s\,ds\asymp\delta_n$. For unit intensity Poisson cities in the square, the expected number $N_I$ of ordered pairs in $I$ is $n m_I(1+O(n^{-1/2}))$, by integrating displacements and bounding the boundary strip. The variance is $O(n)$ uniformly over the bins, even without using their shrinking width. To see this, assign contributions by the tile of the first point in a fixed-size square tiling. Each contribution depends only on finitely many neighboring tile processes and has uniformly bounded second moment by Poisson moments. There are $O(n)$ tiles and boundedly many possibly dependent neighbors per tile. The same variance bound holds for a sum of local costs with these properties, including independent random marks for each tile.

Chebyshev's inequality, a union bound over $O(1/\delta_n)$ bins, and conditioning on exactly $n$ points, an event of probability $\asymp n^{-1/2}$ by Stirling's formula, give
$$
N_I=(1+o(1))n m_I\quad\text{simultaneously with probability }1-o(1)
\tag{2}
$$
in the fixed-$n$ model. Indeed the failure bound for absolute errors greater than $b_n n\delta_n$ about the Poisson means is $O(1/(b_n^2\sqrt n\,\delta_n^3))$; take $b_n\downarrow0$ sufficiently slowly. The same concentration statement with absolute errors $o(n\delta_n)$ holds for the stated local costs in each bin about their **unconditioned** Poisson means.

## 2. Upper bound via independent clipped networks

Choose $L_{\rm ST}<L_0<L$ and a stationary network of density at most $L_0$ with $R\le R_{\rm opt}(L_0)+\xi$ for small $\xi>0$. Use independent copies clipped with perimeters in squares of fixed large side $K$, as in §§4–6 of the main argument. To ensure second moments, if a clipped length exceeds a fixed large cutoff, replace that tile's network by the complete graph on its cities. This only improves the internal distance bounds; its extra mean cost tends to zero as the cutoff grows, by integrability of the complete-graph cost at fixed $K$. Empty and singleton tiles need no internal edges. The internal length now has finite second moment and so does its product with any fixed power of the tile count.

Use the coarse grid and intrinsic-net links of (6)–(7) in the main argument to provide excess at most $\xi$ for separations at least $A$. Buy direct edges for separations at most $a>0$, and for cross-tile pairs at most $A$ apart. The choices in §§4–6 there allow the total expected cost per unit area to be strictly below $L$: choose the grid stretch small, mesh and intrinsic covering radius large, $A$ sufficiently large and $a$ sufficiently small, then $K$ large, and finally the replacement cutoff large. These choices use only a fixed upper bound on the clipped mean density. Use a fixed tiling in the finite problem; the bound on seam costs follows equally by bounding the area within distance $s$ of a seam by $O(ns/K+s\sqrt n)$.

In the area-$n$ window retain the whole tile constructions of the tiles that meet it, sampling independently outside the window when needed. Use the grid in a bounded margin sufficient to include all access links and the rounded-chord grid walks. The boundary cost is $O(\sqrt n)$ in expectation. Extra points outside the city set are legal auxiliary vertices. If desired, clamp vertices to the square, which contracts all lengths. The uncontracted total cost is bounded by a deterministic grid cost plus local tile and pair costs of variance $O(n)$ in the Poisson model. Thus after conditioning on $n$ points it is at most $nL$ with probability tending to one.

For a bin meeting $[a,A]$, bound the sum of excesses by the sum of the internal route excesses for same-tile pairs in that interval and bin, plus $\xi N_I$ for any tail portions. The internal sum has unconditioned mean at most
$$
\big(R_{\rm opt}(L_0)+\xi\big)n m_I.
$$
Indeed, clipping and replacement cannot increase within-tile distances. Integrating the original mean profile over displacements with the same-tile restriction only removes nonnegative terms, and (1) of the main argument applies without assuming isotropy. Internal terms have bounded tile second moments since their separation is bounded away from zero and route lengths are bounded by the internal length. Now (2) and the concentration for local sums bound the maximum bin mean by $R_{\rm opt}(L_0)+2\xi+o(1)$ with probability tending to one. The remaining bins have mean at most $\xi$. Let $L_0\uparrow L$ and $\xi\downarrow0$ and use continuity. This proves the upper half of (1).

## 3. Successful finite configurations can be used after few edits

For the converse suppose along a subsequence
$$
\mathbb P(\Xi_n(L)\le q)\ge p_0>0
\tag{3}
$$
for some finite $q$. We will show $R_{\rm opt}(L)\le q$. Fix small $\xi>0$ and $0<\tau<1/4$. We will rescale by a factor $s\in[1-\tau,1-\tau/2]$. Fix cutoffs $0<a<A$ for actual distances, to be chosen as in §5 below. Impose (2) as an upper bound on the counts in all bins meeting $[a,2A]$, with deterministic relative errors tending to zero. On the event in (3) and these count conditions, there is a network of length at most $n(L+\xi)$ and maximum bin mean at most $q+\xi$. We call such labeled configurations, satisfying both the count and network conditions, good.

For measurability one may require the witnessing network to be from a countable list of finite graph topologies and rational auxiliary positions, including the cities with their exact input coordinates. With the stated slack this still contains the event just described almost surely: choose a near-infimum finite network, represent any used junctions explicitly, perturb auxiliary positions by arbitrarily little and retain the graph walks. Distinct input cities have a positive minimum separation for each fixed configuration. New geometric junctions can only help. Thus we may choose a witness by first index and a compact subset $\mathcal C_n$ of the good configurations of iid measure at least $p_0/2$ for all large $n$.

Let $X$ be $n$ iid labeled points in the original square and $J$ its minimum Hamming distance from $\mathcal C_n$, i.e. the number of coordinates that need changing. The distance is measurable, since sublevel sets are finite unions of inverse images of compact coordinate projections. It changes by at most one when one coordinate is altered. The bounded differences inequality and $\mathbb P(J=0)\ge p_0/2$ give
$$
\mathbb E J=O(\sqrt n),\qquad \mathbb P(J>n^{2/3})=o(1).
\tag{4}
$$
Indeed the lower deviation of size $\mathbb E J$ has probability at most $\exp(-2(\mathbb E J)^2/n)$, and then one uses the upper deviation bound. Choose a closest $Y=Y(X)\in\mathcal C_n$ measurably; for example first pick the matched coordinate set by a finite ordering, then take limits in the compact fiber by nested subdivisions, each time choosing the first closed subbox with a nonempty fiber. The choices are measurable by compact projection. Write $\mu_n$ for the expected measure on positive distances obtained by putting the witnessed excess of **every** ordered pair of $Y$ at its unscaled separation. This is a finite measure and
$$
\mu_n(I)\le(q+\xi)(1+o(1))n\,m_I
\tag{5}
$$
uniformly for the bins in question. No uniformity of the distribution of $Y$ is assumed.

## 4. Poisson tiles, rescaling and recovery of a pointwise profile

Take a random global scale $s$ of smooth probability density $f$ compactly supported in $(1-\tau,1-\tau/2)$. Tile the plane by squares of side $K=s\sqrt n$ with a uniform shift. In each tile independently given $s$, generate a Poisson count $N$ of mean $s^2n$ and a sequence of iid uniform labels in the original area-$n$ square. The actual cities are the first $N$ points scaled by $s$ into the tile. The first $n$ points, regardless of $N$, are $X$ in §3. The actual city process is exactly rate-one Poisson even conditional on the scale and tiling, and $\mu_n$ is independent of the scale.

On the usual event $N\le n,\ J\le n^{2/3}$, install the scaled witness for $Y$, clamping it to the tile if necessary. The extra vertices, including discarded or fictitious cities, are allowed Steiner points. Do not buy a possibly macroscopic segment per changed city. Instead, to connect the changed cities to the witness, put a square mesh of spacing $n^{1/6}$ inside the tile (using adjusted equal spacings between $n^{1/6}/2$ and $n^{1/6}$, with boundary), and link all changed actual cities and one point of the witness to it. This costs $O(n^{5/6})$ per tile and connects the tile. Also buy direct edges to all other actual cities of the same tile within distance $A$ of each changed city. These cost $o(n)$ in expectation: the maximum number of neighbors within fixed distance $A$ in an area-$O(n)$ Poisson tile has expectation $O_A(\log n)$, by covering with $O_A(n)$ boxes of bounded size and using a union bound on their exponential count tails.

If $N>n$ or $J>n^{2/3}$, build a grid-bound tree of length $O(K\sqrt N)$ and all same-tile edges of length at most $A$. This exceptional case costs $o(n)$ in expectation, uniformly in $s$: its probability tends to zero by (4) and the Poisson upper tail, while the two costs have second moments $O_A(n^2)$ by Poisson moments and the fixed-radius pair count estimate of §1. Thus mean internal length density is at most
$$
\frac{L+\xi}{1-\tau}+o(1).
\tag{6}
$$

For distances in $[a,A]$, any nonzero same-tile excess can come only from an unchanged pair in a witness on a usual tile. Its excess is at most the witnessed value since scaling preserves ratios. For each fixed $s$, the expected same-tile excess measure per unit area on this band is therefore bounded above by the pushforward of $\mu_n$ under $u\mapsto su$, divided by $s^2 n$. This follows also directly by averaging over the uniform tile shift in the ordered-pair formula. We may drop the usual-event and label restrictions because all terms are nonnegative. Averaging over scales and changing variables, the bound has density at distance $r\in[a,A]$
$$
\frac1n\int \frac{f(r/u)}{(r/u)^2u}\,\mu_n(du).
\tag{7}
$$
The kernels as functions of $u$ are nonnegative, supported inside $[a,2A]$, and uniformly bounded and Lipschitz for these fixed parameters. Apply (5) with their binwise suprema, and use $\delta_n\to0$. Uniformly for $r\in[a,A]$, (7) is at most
$$
\begin{aligned}
&(q+\xi)(1+o(1))
   \int \frac{f(r/u)}{(r/u)^2u}\,2\pi u\,du +o(1)\\
&\qquad=(q+\xi)\,2\pi r\int f(s)s^{-4}\,ds+o(1)
\le (q+\xi)\,2\pi r(1-\tau)^{-4}+o(1).
\end{aligned}
\tag{8}
$$
This smoothing is necessary: a bin average alone need not control a pointwise two-city conditional mean.

## 5. Finish

Before fixing the band, use the internal density bound (6) with a fixed slack to choose grid mesh and intrinsic covering radius in (6)–(7) of the main argument. Choose them so the extra density is less than $\xi$ for large $n$ and so all distances at least some fixed $A$ have excess at most $\xi$. Buy all intertile edges up to that $A$, and all edges up to a sufficiently small fixed $a>0$, at additional density at most $\xi$ by (8) of the main argument. These choices do not depend on $n$: the internal estimate (6) holds for **every** fixed band, with only the vanishing errors depending on it. Use an independent uniform shift of the coarse grid; its mesh need not divide the rescaled tile side. Delete any unneeded components in empty tiles. The joint construction is stationary and has mean density at most $(L+\xi)/(1-\tau)+3\xi$ for all large $n$. In the band divide (8) by $2\pi r$, using $r\ge a$; above and below it use the direct bounds. We obtain
$$
R_{\rm opt}\big((L+\xi)/(1-\tau)+3\xi\big)
\le (q+\xi)(1-\tau)^{-4}+\xi .
$$
Let $\xi,\tau\downarrow0$ and use continuity from the main theorem. This gives $R_{\rm opt}(L)\le q$, as required to rule out (3) for every smaller $q$. Together with §2 this proves (1).

