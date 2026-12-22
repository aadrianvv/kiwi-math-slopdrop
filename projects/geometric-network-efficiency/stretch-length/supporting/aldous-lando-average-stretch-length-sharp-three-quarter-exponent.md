# Aldous–Lando's average stretch–length exponent is \(3/4\)

**Campaign priority.** The [18 December all-dimensional manuscript](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/geometry/aldous-lando-steiner-stretch-length-sharp.md) already contains the matching planar Steiner order. The proof here is an alternative, not a second closure or a new ranked result.

Let \(Z_n\) consist of \(n\) independent uniform cities in \(Q_n=[0,\sqrt n]^2\). For a configuration \(z\), let
\[
 \psi_n(z,s)=n^{-1}\inf\{\operatorname{len}(N): S(N)\le s,\ N\text{ connects }z\},
 \qquad
 S(N)=\max_{u\ne v\in z}\frac{d_N(u,v)}{|u-v|}.
\]
As in [Aldous–Lando (2015), §1](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=2), the roads are straight segments with unrestricted Steiner junctions, including junctions at intersections. Their §2 establishes \(\Psi^{\rm ave}(s)=\lim_{n\to\infty}\mathbb E\psi_n(Z_n,s)\) for fixed \(s>1\).

**Theorem.** \(\Psi^{\rm ave}(1+\varepsilon)\asymp\varepsilon^{-3/4}\) as \(\varepsilon\downarrow0\). In fact, for absolute constants, uniformly in all sufficiently large \(n\) and \(0<\varepsilon\le\varepsilon_0\),
\[
 \mathbb E\psi_n(Z_n,1+\varepsilon)
 \asymp \min\{\varepsilon^{-3/4},\,n^{3/2}\},
 \qquad
 \mathbb P\!\left[\psi_n(Z_n,1+\varepsilon)
       \ge c\,\min\{\varepsilon^{-3/4},\,n^{3/2}\}\right]\ge 1-e^{-c'n}.
\]
The lower bound uses long, thin rectangles with disjoint angular length accounting; it works for every feasible network after the city sample is drawn.

**Scope and priority.** This answers the *average-case exponent* question in the [author's posted problem](https://www.stat.berkeley.edu/~aldous/Research/OP/stretch.html) and the [2015 introduction](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=3). Aldous–Lando [Corollary 6.5](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=17) already supplies the average upper exponent \(3/4\); their [Proposition 7.1](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=19) gives the lower exponent \(3/8\) by counting crossings of a line without separating road orientations. The author-linked [Haoyu Wang note](https://www.stat.berkeley.edu/~aldous/Papers/lando_wang.pdf) improves fixed-stretch *worst-case* constants. For the lower bound we use the near-parallel length argument and angular accounting also found in [Bhore–Tóth, STACS 2021, Lemma 3 and §4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol187-stacs2021/LIPIcs.STACS.2021.13/LIPIcs.STACS.2021.13.pdf#page=4), combined here with occupied rectangles in the city sample. The sharp worst-case lightness results of [Bhore–Tóth](https://doi.org/10.1137/22M1502707) concern length divided by the particular input's MST and do not give the present Poisson/binomial area-normalized lower bound. Targeted searches did not locate the matching average-case lower. No worst-case exponent or leading constant is asserted.

## 1. One occupied rectangle forces nearly parallel road length

Use auxiliary \(\eta\ge\varepsilon\), \(0<\eta\le10^{-4}\), and put \(H=\eta^{-1/4}\), \(w=\eta^{1/4}\), so \(Hw=1\) and \(w/H=\sqrt\eta\). In coordinates whose vertical axis has the direction being tested, use a tile
\[
 [-16w,16w]\times[-4H,4H]
\]
and its two end rectangles \([-w/2,w/2]\times[-2H,-H]\) and \([-w/2,w/2]\times[H,2H]\), each of area one. A tile is occupied for this test if each end rectangle contains a city. Fix any two such cities \(a,b\), one at each end. Then \(d=|b-a|\in[2H,5H]\), and the chord makes angle at most \(\sqrt\eta/2\) with the upward axis.

In any feasible network choose a route of length at most \((1+2\eta)d\), with no repeated portion (split intersections into junctions and erase loops if needed). Every point \(x\) on the route has \(|x-a|+|x-b|\le(1+2\eta)d\). This ellipse has semimajor axis at most \(2.51H\), semiminor axis at most \(5.01w\), and midpoint within transverse distance \(w/2\) and axial distance \(H/2\) of the tile center. For the transverse coordinate, project the major axis using the chord tilt \(\sqrt\eta/2\), and use the whole minor axis: the resulting distance is less than \(7w\). For the axial coordinate the bound \(H/2+2.51H+5.01w(\sqrt\eta/2)<4H\) suffices. Thus the route is strictly inside the tile.

Call a road good for this direction if its **unoriented** angle modulo \(\pi\) from the tile axis is at most \(10\sqrt\eta\). Along the oriented route from \(a\) to \(b\), write \(\vartheta_e\in[0,\pi]\) for each piece's actual directed angle from \(b-a\). Telescoping the projection onto the chord gives
\[
  \sum_e |e|(1-\cos\vartheta_e)=\operatorname{len}(\text{route})-d
       \le 2\eta d.
\]
For a piece that is not good, even its unoriented angle from the chord is at least \(9\sqrt\eta\), hence so is \(\vartheta_e\). Since \(1-\cos\vartheta\ge 2\vartheta^2/\pi^2\) on \([0,\pi]\), the *total* length of non-good pieces is at most \(\pi^2 d/81<d/2\). So an occupied tile requires at least \(d/2\ge H\) units of good road length inside that tile. This argument does not assume the path is monotone, contained in the chord strip a priori, or picked independently of the cities.

## 2. Simultaneous angular and spatial packing

Choose \(J=\lfloor\pi/(40\sqrt\eta)\rfloor\) evenly spaced directions modulo \(\pi\). Their good cones are disjoint, and \(J\ge c_0\eta^{-1/2}\). For each direction separately tile the plane by copies of the corresponding \(32w\)-by-\(8H\) rectangle and keep the tiles wholly contained in \(Q_n\). The tilings for different directions need not align. All costs in one tiling are charged in disjoint tile interiors; between different tilings a road portion can be charged only once, because its angle can be good for only one direction. For a finite network the length can always be measured after splitting at crossings and merging collinear overlaps; even if edges were counted with multiplicity originally, this only decreases length. Thus, writing \(M_j\) for the number of occupied retained tiles in direction \(j\), every feasible network satisfies
\[
 \operatorname{len}(N)\ \ge H\sum_{j=1}^J M_j .                         \tag{1}
\]

Set \(\eta=\max\{\varepsilon,(200/\sqrt n)^4\}\); as \(n\) becomes sufficiently large, \(\eta\le10^{-4}\) whenever \(\varepsilon\le10^{-4}\). Each tile has area 256 and diameter at most \(33H\le(33/200)\sqrt n\). Every point of \(Q_n\) at distance more than \(33H\) from its boundary belongs to a wholly contained tile, so every direction has at least \(c_1n\) retained tiles. For the binomial sample the occupation probability of each tile is exactly \(1-2(1-1/n)^n+(1-2/n)^n\), bounded below uniformly for large \(n\). Taking expectations in (1), dividing by \(n\), and using \(HJ\gtrsim\eta^{-3/4}\) proves the stated mean lower bound.

For the probability bound, first make the cities a rate-one Poisson process on \(Q_n\). Within each orientation the tile tests are independent Bernoulli with parameter \((1-e^{-1})^2\), so the probability that \(M_j<c_2 n\) is at most \(e^{-c_3n}\). No independence between directions is required. There are \(J=O(n)\) directions under the cutoff definition of \(\eta\), so a union bound works. Conditioning on exactly \(n\) cities gives the binomial model and increases failure probability by at most \(O(\sqrt n)\) by the Poisson mass at its mean. Adjusting constants in the exponential, (1) gives the assertion.

## 3. Upper bound and limit order

For the sequential \(\Psi^{\rm ave}\) statement the upper bound is exactly Corollary 6.5. For the uniform mean version, their [§6.2 cone network](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=16) on the whole plane, scaled to Poisson intensity two, has stretch at most \(1+\varepsilon/2\) and expected road length per area \(O(\varepsilon^{-3/4})\): take \(k\asymp\varepsilon^{-1/2}\) in Proposition 6.4 and use \(L_k\le\sqrt{2k}\) (changing intensity only multiplies the density by \(\sqrt 2\)). Any two of its cities in \(Q_n\) admit a finite route of length at most \((1+\varepsilon)\) times their separation. They can all be routed using roads inside a deterministic square of side \(O(\sqrt n)\) containing \(Q_n\), since the total length of each such route is at most \(2\sqrt{2n}\). For finitely many cities take the union of one finite route per pair, giving a finite admissible network of length no more than the length of roads in that larger square.

Condition the intensity-two Poisson process on \(K=\#Q_n\ge n\), and choose \(n\) of its cities there uniformly; these have exactly the law \(Z_n\). The expected length of roads in the larger square under this conditioning is at most the unconditioned expected length divided by \(\mathbb P(K\ge n)\), which is bounded below by an absolute positive constant for large \(n\). This establishes the uniform \(O(\varepsilon^{-3/4})\) normalized mean bound without needing a finite-box approximation uniform in \(\varepsilon\). Independently the complete straight-segment graph gives the deterministic \(O(n^{3/2})\) normalized length bound. Finally take \(n\to\infty\) with \(\varepsilon\) fixed, as in the definition of \(\Psi^{\rm ave}\), and then \(\varepsilon\downarrow0\).
