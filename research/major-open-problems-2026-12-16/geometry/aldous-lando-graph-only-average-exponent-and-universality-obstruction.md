# The graph-only extension of Aldous–Lando has a different worst-case exponent bound

**Campaign priority.** The [18 December all-dimensional midpoint manuscript](aldous-lando-poisson-all-d-midpoint-upper.md) already proved the graph-only random exponent without crossing junctions. This is a planar alternate construction and finite-binomial formulation; do not count the exponent or the model comparison as a new ranked closure.

Keep the area-\(n\) square and \(n^{-1}\)-normalized road length of the [Aldous–Lando study](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=2), but allow edges only between the original cities and take ordinary graph path distance, so one **cannot switch roads at an intersection that is not a city**. Let \(\psi_n^{G}(z,1+\varepsilon)\) be the optimum under this convention. This is their graph-network comparison (see [§4](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=10) and the missing intersection junction in Fig. 5, p. 14); it does not change the stated Steiner curves.

**Theorem (graph-only average).** Uniformly for large \(n\) and small \(\varepsilon>0\),
\[
 \mathbb{E}\psi_n^{G}(Z_n,1+\varepsilon)
     \asymp \min\{\varepsilon^{-3/4},n^{3/2}\}.
\]
Thus the graph-only average has exponent \(3/4\) in the order \(n\to\infty\) before \(\varepsilon\downarrow0\), for both \(\liminf\) and \(\limsup\).

**All-model comparison.** In that order the two [Steiner curves](aldous-lando-steiner-stretch-length-sharp.md) and the graph-only average curve all have exponent \(3/4\). The graph-only worst exponent is \(3/2\), *already by Tóth* (2022 conference / 2024 journal, see §2). Consequently the [broader common-exponent speculation on p. 3](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=3) is false across all four models, though it is true for the two Steiner curves as defined in the original problem. We do not claim the existence of the individual graph-only thermodynamic limits.

## 1. Average upper without intersection junctions

Let \(H=\varepsilon^{-1/4}\), \(\sigma=3/2\) and \(\eta_j=\varepsilon 2^{-j}/4\). Include every city edge of length \(r\le H\). For \(H\sigma^j<r\le H\sigma^{j+1}\), \(j\ge0\), join \(a,b\) of separation \(r\) only if their central candidate rectangle contains no other city. The rectangle is centered at the midpoint and aligned with \(ab\), of half-length \(r/32\) and half-width \(r\sqrt{\eta_j}/32\).

For every point \(w\) of this rectangle the two projected longitudinal distances are \(t_\pm\ge15r/32\), with \(t_++t_-=r\); the common absolute transverse offset is \(|h|\le r\sqrt{\eta_j}/32\). Thus
\[
 |a-w|+|w-b|\le r+\tfrac12 h^2(t_+^{-1}+t_-^{-1})
 \le(1+\eta_j)r,
 \qquad
 \max\{|a-w|,|w-b|\}\le0.6r<H\sigma^j .
\]
The last strict inequality uses \(r\le H\sigma^{j+1}\) and \(0.6\sigma<1\). If the edge was omitted, split through a city in this rectangle. Along either branch of this recursion the scale index falls strictly until reaching included edges. By induction on \(j\) the resulting path length is at most \(r\prod_{\ell=0}^j(1+\eta_\ell)\), since the stretch of either child is bounded by the product through \(j-1\). This product is at most \(e^{\varepsilon/2}\le1+\varepsilon\) when \(0<\varepsilon\le1\). The constructed graph therefore needs no intermediate switching at crossings.

The area of the candidate rectangle inside \(Q_n\) is at least \(r^2\sqrt{\eta_j}/512\), uniformly even near corners. To see it, the rectangle is in the open ball of radius \(r/16\) about the midpoint. The midpoint is at distance less than \(r/10\) from at most one side of the square. For opposite sides this follows from \(r\le\sqrt{2n}\). For two adjacent sides the endpoints, by nonnegativity and the midpoint formula for their distances from those sides, would both belong to the same corner square of side \(r/5\), contradicting their separation \(r\). Thus at most one side clips the rectangle, and it retains at least half the area by central symmetry and the midpoint's containment.

Conditional on two binomial city locations \(a,b\), the other \(n-2\) cities are still iid uniform, so the probability the edge is retained at scale \(j\) is at most \(\exp(-c r^2\sqrt{\eta_j})\), for \(n\ge4\). Integrating the lengths over pairs and using the upper polar volume \(2\pi r\,dr\) for the displacement from each first endpoint gives
\[
 \mathbb E\psi_n^{G}(Z_n,1+\varepsilon)
 \le C H^3\left(1+\sum_{j\ge0}\sigma^{3j}
           \exp\{-c'(\sigma^2/\sqrt2)^j\}\right)
 \le C' \varepsilon^{-3/4}.
\]
Here \(H^2\sqrt\varepsilon=1\) and \(\sigma^2/\sqrt2>1\). The complete graph gives the cap \(O(n^{3/2})\). The lower bound follows from the [average Steiner result](aldous-lando-steiner-stretch-length-sharp.md), because a Steiner network can only improve the optimum.

This improves the graph upper order \(O(\varepsilon^{-3/2})\) obtained in Aldous–Lando (4.3) by \(\theta\)-graphs. [Alewijnse–Bouts–ten Brink–Buchin](https://arxiv.org/pdf/1401.1085#page=3) use empty ellipses and mandatory edges to study efficient greedy-spanner construction on random points. Here the central void instead determines which edges can be omitted via **scale-decreasing midpoint splitting with an explicit stretch budget**, and yields the claimed area-normalized length order. Searches did not turn up that order as a prior stated result.

## 2. Tóth's exact prior graph-worst exponent

[Csaba D. Tóth, *Minimum Weight Euclidean (1+ε)-Spanners*, Theorem 1 and §2.2](https://arxiv.org/pdf/2206.14911#page=2) gives the tight worst-case weight order \(\varepsilon^{-3/2}\sqrt n\) for \(n\) points in the *unit* square in the regime needed here, \(n\to\infty\) at fixed \(\varepsilon\). See the [author's publication record](https://csabatoth.org/publications.html) for the WG 2022 and European Journal of Combinatorics 118 (2024), 103927 versions. Rescale lengths by \(\sqrt n\) to \(Q_n\) and divide them by \(n\); this gives the worst area-normalized exponent \(3/2\). Both bounds and the separated-row lower mechanism are credited to Tóth (earlier forced-copy geometry also appears in Le–Solomon). His deterministic integer-grid case is different from the binomial average and gives only a \(3/4\) lower exponent with an \(\varepsilon^{-1}\log(1/\varepsilon)\) upper bound (Theorem 2). We use the graph-worst result only in the sequential order just stated, with no joint \((n,\varepsilon)\) lower assertion from the published cutoff.
