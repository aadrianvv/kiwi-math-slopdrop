# Increasing subsequences and monotone Brownian restrictions in high dimension

We propose the first-order high-dimensional exponent for two problems about coordinatewise order. All comparisons are weak, with time increasing. The dimension $d$ is fixed while the sample length tends to infinity. The asymptotic in $d$ concerns the resulting exponents.

* For [Angel, Balka and Peres, Question 5.2](https://arxiv.org/abs/1407.2860), let $L_n$ be the longest increasing subsequence length of $S_0,\ldots,S_{n-1}$, where $S$ is a random walk with iid increments of mean zero and covariance $I_d$. This includes the simple walk by rescaling. No independence of coordinates within a step is required.
* For [Balka and Peres, Question 1.10](https://arxiv.org/abs/1406.2789) and [Angel, Balka, Máthé and Peres, Question 1.8](https://arxiv.org/abs/1504.04789), consider subsets of $[0,1]$ on which standard $d$-dimensional Brownian motion is increasing in every coordinate.

**Theorem.** There are deterministic numbers $a_d,b_d$ with
$$
 a_d=\frac{1-O(\log d/d)}d,\qquad
 b_d=\frac{1+O(\sqrt{(\log d)/d})}d
$$
such that for all large $d$ and each $\epsilon>0$ the following hold.

1. With probability tending to one, $n^{a_d-\epsilon}\le L_n\le n^{b_d+\epsilon}$. The same bounds hold for $\mathbb E L_n$ for large $n$.
2. Almost surely there exists a compact increasing restriction of Hausdorff dimension at least $a_d$, and every increasing restriction has upper Minkowski dimension at most $b_d$.

In particular the upper exponent in the last part of Question 5.2 can tend to zero. The [fixed-dimensional argument](../../p5d-fixed-covariance.md) identifies a common exponent for Brownian motion and simple walks, without evaluating it at fixed small $d$. See the [source notes](PRIOR.md).

## 1. A common counting variable

Use $L_n$ as above for discrete walks. In the Brownian proof let $L_n$ be the maximum number of distinct unit intervals $[j,j+1]$, $0\le j<n$, in which one can choose one time each to obtain an increasing chain. We permit equal times at shared endpoints. The variable is measurable by compactness, since for each fixed selection of intervals, existence of witnesses is closed in the uniform topology on paths. Either count is subadditive under concatenation and its value on a block depends only on the increments within that block.

In either model, for $p\ge1$,
$$
 \|L_n\|_{2p}\le C p\,\mathbb E L_n. \tag{1}
$$
Indeed, take $u=\lceil 2\mathbb E L_n\rceil$. Stop at the first whole interval count (or discrete prefix length) where the optimum reaches $u$. Its probability of occurring by $n$ is at most $1/2$. By independence after that stopping index and subadditivity, $\Pr(L_n\ge ku)\le 2^{-k}$ inductively, yielding (1).

We use three estimates for blocks of length $m$ or longer. For the walk, all statements hold when $m$ is sufficiently large depending on $d$ and the law. This follows by the multivariate central limit theorem and the functional CLT, always with $d$ fixed. For Brownian motion the corresponding estimates follow by scaling. A block includes both endpoints for controlling displacements. Increments of abutting blocks are independent.

* On a block of length $l\ge m$, the probability of sup displacement from the start in any coordinate exceeding $d^2\sqrt l$ is at most $e^{-c d^4}$ for some absolute $c>0$, by the Brownian reflection principle and a union bound.
* For a gap of length $l\ge m$, the probability that its displacement is at least $-1/d$ times $\sqrt l$ in **every** coordinate is at most $2^{-d+O(1)}$. Similarly the probability of exceeding $+\sqrt l/d$ in every coordinate is at least $2^{-d-O(1)}$. The additive constants in these exponents are absolute, by independence in the Gaussian limit.
* For two blocks of length $m$ separated by at least $m$, the probability that some value in the first is coordinatewise below some value in the second is at most $2^{-d+O(\log d)}$. Indeed, subdivide both blocks into $d^{10}$ pieces of nearly equal integer length. Except with probability at most $2d^{10}e^{-cd^4}$, each such piece stays within $2\sqrt m/d^3$ of its start in sup norm. A comparable pair then forces the displacement between two of the subdivision starts to be at least $-\sqrt m/d$ in each coordinate. Use the second estimate and sum over at most $d^{20}$ pairs. In the discrete case increase the lower threshold for $m$ to ensure the first estimate applies on the pieces.

## 2. Upper bound

Let $A=d^{320}$, $D=2^{\lceil\sqrt{d\log_2 d}\rceil}$, $B=AD$ and $p=d-100\log_2 B$. For sufficiently large $d$ we have $p\ge1$. We prove
$$
 \mathbb E L_{Bm}^p\le 2B\,\mathbb E L_{Am}^p. \tag{2}
$$
Partition the time domain into $B$ cells of length $m$ and consider the occupied cells of a maximizing chain. For Brownian motion use the indices of its chosen unit intervals to assign cells. We bound the moment by adding nonnegative costs over all possible patterns.

If the occupied cells fit within $A$ consecutive cells, the cost is at most $B\,\mathbb E L_{Am}^p$ by summing over all such windows. We use two arguments for the other patterns.

### At least 32 occupied cells

Fix a pattern of $k\ge32$ occupied cells. The length is at most the sum of their individual counts. Charge its $p$th power to their $p$th powers with factor $k^{p-1}$ by convexity. Group the ordered occupied cells in disjoint consecutive groups of four, ignoring a remainder. The first and third cells in each group must admit a comparable pair. These events depend on disjoint increment intervals. When charging a particular cell we discard the event for its own group, so all retained events are also independent of its count. The total relative to $\mathbb E L_{Am}^p$ is bounded by
$$
 \sum_{k=32}^B B^k k^p
 \left(2^{-d+O(\log d)}\right)^{\lfloor k/4\rfloor-1}=o(1)
$$
as $d\to\infty$. Indeed $\lfloor k/4\rfloor-1-\log_2 k\ge k/32$ for $k\ge32$ and $\log B=o(d)$.

### Between 2 and 31 occupied cells

For each pattern choose a scale $s=d^{10j}$ for some $0\le j\le30$ so that no successive difference of occupied cell indices lies in $[s,d^{10}s)$. There are at most 30 differences. Group cells into runs with successive differences below $s$. Take the full interval from the beginning of each run's first cell through the end of its last. These $r$ intervals have lengths at most $31sm\le Am$, and gaps of length at least $(d^{10}s-1)m$. We have $r\ge2$ by the large span.

Condition on the increments inside these run intervals. Call them regular if each stays within $d^2$ times the square root of its length from its own start in sup norm. For regular runs a chain meeting them all requires every gap displacement to be at least $-\sqrt l/d$ in every coordinate, where $l$ is that gap's length. Indeed the two endpoint corrections cost at most $3d^2\sqrt{31sm}$, less than $\sqrt l/d$ for large $d$. The gaps are independent of these conditioned increments and of one another. The sum of run counts therefore contributes at most
$$
 r^p 2^{(-d+O(1))(r-1)}\mathbb E L_{Am}^p
$$
to the moment for this regular pattern. On failure of regularity, Cauchy–Schwarz and (1) instead bound its cost by $(Cpr)^p e^{-c'd^4}\mathbb E L_{Am}^p$. There are at most $31 B^{31}$ patterns. Since $\log_2 r\le r-1$ and $d-p=100\log_2 B$, their combined cost is $o(\mathbb E L_{Am}^p)$. This proves (2).

Iterate (2) along $n=A m_0 D^j$ with $m_0$ sufficiently large. By monotonicity at intermediate sizes,
$$
 \|L_n\|_p\ll_{d,\mathrm{law}} n^{b_d},\qquad
 b_d=\frac{\log(2B)}{p\log D}
     =\frac{1+O(\sqrt{(\log d)/d})}{d}.
$$
Markov proves the walk upper bound. For Brownian motion on $[0,1]$, the maximal count on the grid of mesh $1/n$ has the law of $L_n$ by scaling. Markov and Borel–Cantelli on dyadic $n$ give the claimed simultaneous upper Minkowski bound. Indeed every increasing set meets at most this many grid intervals.

## 3. Lower bound

Use $q=d^2 2^d$ disjoint trials per parent interval, each consisting of two children of length $l$ separated by a gap of length $d^8l$. The length ratio from parent to child is $J=q(d^8+2)$. Set $a_d=\log 2/\log J$. If both child paths stay within $d^2\sqrt l$ in sup norm from their starts and the gap has displacement exceeding $d^3\sqrt l$ in each coordinate, then every value in the second child dominates every value in the first.

For walks start with length $l_0$ sufficiently large for the estimates in §1. A block of length $J^j l_0$ is successful if its count is at least $2^j$. The success probability is at least $1/2$ at all levels by induction. At the next level each trial works with probability at least $(1/2-e^{-cd^4})^2 2^{-d-O(1)}$ by independence, and the $q$ trials are independent. Thus the failure probability is at most $\exp(-c''d^2)$. This gives the expectation lower bound. For high probability, take disjoint blocks of the largest such length at most $n/\log n$. With probability tending to one some block succeeds, giving the asserted exponent.

For Brownian motion, ask for a complete binary tree through depth $j$, using at each split one of the trials above satisfying the two displacement conditions. The same induction applies starting at depth zero, by scaling. The events decrease with $j$, so with probability at least $1/2$ trees exist through every depth. Finite branching gives an infinite tree. The compact limit set is increasing by separation at the first differing child. It has Hausdorff dimension at least $a_d$ by putting equal mass on the two children at every split. A time interval of length between $J^{-j-1}$ and $J^{-j}$ meets at most two level-$j$ intervals of length $J^{-j}$, each carrying mass $2^{-j}$. Independent attempts on disjoint deterministic intervals in $[0,1]$ give such a set almost surely. This completes the proof.
