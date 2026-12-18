# The sharp average-case exponent in the Aldous–Lando stretch–length problem

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending. The [matching graph-only upper bound](aldous-lando-poisson-all-d-midpoint-upper.md) gives the sharp exponent in every dimension.

Let \(N\) independent uniform points be placed in a square of area \(N\) (the rate-one finite-volume model of [Aldous–Lando, 2015](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=2)). Form a connected straight-line network containing these cities, with arbitrary Steiner vertices and turns at intersections. Its stretch is the supremum over city pairs of route distance divided by Euclidean distance. Let \(\Psi^{\rm ave}(s)\) be the \(N\to\infty\) expected optimal length per unit area for stretch at most \(s\), as in their equation (2.6).

**Theorem.** As \(s\downarrow1\),
\[
\boxed{\ \Psi^{\rm ave}(s)\asymp(s-1)^{-3/4}\ }.
\]
The upper bound is [Aldous–Lando Corollary 6.5](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=17); the new lower bound replaces their exponent \(3/8\) from [Proposition 7.1](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=19). This answers the average-case Steiner part of their scaling question in §1 and on [Aldous's open problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/stretch.html), not the worst-case or non-Steiner parts, nor a sharp multiplicative constant.

The lower argument in fact applies in every fixed \(d\ge2\) for \(N\) independent uniform points in a \(d\)-cube of volume \(N\). With \(\epsilon=s-1\), it gives a liminf in \(N\) of the expected optimal length per unit volume of at least
\[
c_d\epsilon^{-(d^2-1)/(2d)}.
\]
We use the near-parallel-path principle from Euclidean Steiner spanner lower bounds (see [Bhore–Tóth, 2021, Lemma 3 and §3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol187-stacs2021/LIPIcs.STACS.2021.13/LIPIcs.STACS.2021.13.pdf#page=4)), and give its one-line directed version. Their comparison is for specially placed deterministic grids and **lightness relative to the MST**, not the random length density. The new combination is a random population of isolated pairs at the right distance scale and charging their disjoint road lengths. Targeted searches found the earlier related results but not this matching average-case exponent.

## 1. A deterministic charge for isolated pairs

Write \(\theta=\sqrt\epsilon\), and assume \(0<\theta\le1/4\). Let \(v_k\) be the volume of a unit ball in \(\mathbb R^k\). For a length scale \(R>0\), a pair \(u,v\) at distance in \([R,2R]\) is called isolated in a specified ordering if its cylinder
\[
D(u,v)=\{u+t e+w:\ |t|\le12R,\ w\perp e,\ |w|\le40\theta R\},
\quad e=(v-u)/|v-u|,
\]
contains no other city. An unordered pair is used if it is isolated in at least one ordering, and we fix such an ordering.

Any network of the required stretch must give this pair a simple polygonal path of length \(L\le(1+\epsilon)|v-u|\). For a finite network one may subdivide intersections and choose a shortest path, removing loops. If an infimum over paths rather than an attained route is used, take lengths \(\le(1+2\epsilon)|v-u|\) and adjust the harmless angle constant; the finite-volume formulation already suffices. Every path point \(z\) lies in the prolate spheroid \(\{|z-u|+|z-v|\le(1+\epsilon)|v-u|\}\), hence at distance at most
\[
\tfrac12|v-u|\sqrt{(1+\epsilon)^2-1}\le2\theta R
\]
from the pair's axis. Call a traversed edge good if its directed angle to \(e\) is at most \(4\theta\). If its lengths and angles are \(l_j,\varphi_j\), projection gives
\[
\sum_j l_j(1-\cos\varphi_j)=L-|v-u|\le\epsilon|v-u|.
\]
For a bad edge the coefficient is at least \(1-\cos(4\theta)\ge4\theta^2\), so the good road length of this simple path is at least \(3|v-u|/4\).

Two distinct isolated pairs cannot share a good road portion of positive length. Indeed if they do, take a common point \(z\) on collinear good segments of their two paths. Their undirected axes differ by angle at most \(8\theta\), allowing reversal. For either endpoint \(w\) of the second pair, the coordinate of \(w-z\) parallel to the second axis is at most \(3R\) in magnitude (even the full path length is \(<3R\)), and its perpendicular coordinate has norm at most \(2\theta R\). Therefore its perpendicular distance to the first axis is at most \(2\theta R+3R\cdot 8\theta+2\theta R=28\theta R\). Its magnitude of axial displacement from the first endpoint \(u\) is at most \(|w-z|+|z-u|\le6R\). Both second-pair endpoints belong to \(D(u,v)\), contradicting isolation unless the unordered pairs are identical. Intersections of noncollinear pieces have zero road length. Thus the network length is at least \((3R/4)\) times the number of isolated unordered pairs, uniformly over every network chosen after seeing the cities.

## 2. Counting in the exact binomial model

Set
\[
R=(24v_{d-1}40^{d-1})^{-1/d}\theta^{-(d-1)/d}.
\]
The isolation cylinder has volume exactly \(24R\,v_{d-1}(40\theta R)^{d-1}=1\). First fix \(\epsilon\) and let \(N\) tend to infinity. Let \(Q_N^-\) be the part of the volume-\(N\) cube at least \(30R\) from its boundary. For first endpoint \(u\in Q_N^-\), the entire distance annulus from \(R\) to \(2R\) and every resulting cylinder lie inside the original cube (since \(12R+40\theta R\le22R\)). Conditional on both endpoint locations, the probability the cylinder has no other city is exactly \((1-1/N)^{N-2}\). Consequently the expected number of isolated unordered pairs is at least
\[
\frac12\frac{N(N-1)}{N^2}|Q_N^-|\,v_d(2^d-1)R^d\,
  (1-1/N)^{N-2}.
\]
The \(1/2\) accounts for at most two counted orderings of the same pair. Dividing the deterministic lower bound by \(N\), taking expectation and then the liminf, with \(|Q_N^-|/N\to1\), yields \(c_d R^{d+1}\). Equivalently this is \(c_d'\epsilon^{-(d^2-1)/(2d)}\). For \(d=2\) use the existence of the Aldous–Lando limit and their cited upper bound to conclude \(\asymp\). The same local charge could be counted directly for a stationary intensity-one Poisson process by two-point Campbell, but no finite-to-infinite exchange is needed here.
