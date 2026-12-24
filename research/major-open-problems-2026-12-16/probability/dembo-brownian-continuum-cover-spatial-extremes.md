# Joint spatial extremes for the Brownian continuum cover time

This companion to [Dembo's Open Problem 10](dembo-brownian-continuum-cover-time-gumbel.md) uses its notation and uniform spectral estimates. On any smooth closed connected \(d\)-dimensional manifold, \(d\ge3\), let \(H_r(y)\) be the time to hit the closed radius-\(r\) ball about \(y\) and put \(C_r(A)=\sup_{y\in A}H_r(y)\). If \(A_1,\ldots,A_m\) are pairwise disjoint Borel regions whose boundaries have volume zero and whose volumes \(V_i\) are positive, then uniformly over starting points,
\[
 \mathbb P\!\left(\frac{\kappa_r}{V}C_r(A_i)-b_r\le x_i,\ i=1,\ldots,m\right)
 \longrightarrow
 \exp\left[-\sum_{i=1}^m\frac{V_i}{V}e^{-x_i}\right].                \tag{1}
\]
The same conclusion holds for open-ball hitting times. Thus the finite joint laws of regional maxima are those of the max functional of a Poisson point process on \(M\times\mathbb R\) of intensity \(dv(y)e^{-x}dx/V\). This is an assertion about regional maxima, not about a continuum count of connected components.

In particular any measurable approximate last point \(Y_r\) with \((\kappa_r/V)(C_r(M)-H_r(Y_r))\to0\) in probability converges in law to uniform volume, jointly and independently of the centered Gumbel cover clock. There is such a selection without asserting existence or uniqueness of an exact last point: use the first point in a fixed countable dense subset whose hitting time lies within a positive \(o(V/\kappa_r)\) of the supremum. The closed-ball hitting-time function of the center is lower semicontinuous since its sublevel sets are the closed sausages of the fixed path.

[Goodman–den Hollander, §1.6.1](https://arxiv.org/pdf/1211.3630#page=9) gives a Poisson heuristic and a leading large-deviation statement for the porous Brownian torus. This companion specifies the joint finite-intensity limit at the last-cover window for radius-ball hitting targets in arbitrary continuity regions; it does not address their more general conjectured subtypical large-deviation law or component shapes for arbitrary target sets. In the discrete torus, [Belius 2013](https://arxiv.org/abs/1202.0190) previously obtained a last-site Poisson law. No transfer from the discrete model is assumed.

## 1. Multitime survival of separated target families

Here \(L=\log(1/r)\), \(D=rL^J\) with a large fixed \(J\), \(t_i=(V/\kappa_r)(b_r+x_i)\), and a finite fixed set of types of time \(x_i\) is used. Suppose compact local groups \(K_i\) of a bounded total number of comparable-radius geodesic balls are separated by \(D/2\), each group of diameter \(O(D)\). Each is to be avoided up to its own \(t_i\); there can be several groups with the same deadline. For a deterministic start at distance at least \(r^{1/2}\) from every ball center,
\[
 \mathbb P\bigl(H_{K_i}>t_i\text{ for all }i\bigr)
  =(1+o(1))\exp\left[-\sum_i \frac{t_i}{V}
                      \operatorname{cap}(\widetilde K_i)\right],       \tag{2}
\]
uniformly over the family. For all starts this expression without \(1+o(1)\), multiplied by a fixed constant, is an upper bound. Normal-coordinate targets \(\widetilde K_i\) use the caps in the main theorem, §1.

For a proof let \(0=s_0<s_1<\cdots<s_\ell\) be the ordered distinct deadlines, and \(B_j=\bigcup_{i:t_i\ge s_j}K_i\). Markov composition gives the exact probability as
\[
  \bigl(P^{B_1}_{s_1} P^{B_2}_{s_2-s_1}\cdots P^{B_\ell}_{s_\ell-s_{\ell-1}}
                 \mathbf1\bigr)(x),
\]
where \(P^B\) is killed on the closed set \(B\). For any positive target deadline gap the time span is at least \(c r^{2-d}\) (equal deadlines are combined); the first time is even of order \(Lr^{2-d}\). Replace each operator by its ground-state projection times \(e^{-\lambda_{B_j}(s_j-s_{j-1})}\). The \(L^2\) error is at most \(e^{-g_*(s_j-s_{j-1})}\) by the killed second eigenvalue estimate; for the first factor, time-one smoothing gives the \(L^2\to L^\infty\) error with an additional fixed multiplier. A telescoping replacement, with contracted subsequent operators and bounded first evaluation, bounds the total absolute error by \(C e^{-c r^{2-d}}\). This is negligible relative to the main product, which is \(e^{-O(L)}\). If \(\phi_j\) is the corresponding positive normalized eigenfunction, the product coefficient is
\(\phi_1(x)\langle\phi_1,\phi_2\rangle\cdots\langle\phi_{\ell-1},\phi_\ell\rangle\int\phi_\ell\,dv\).
It is \(1+o(1)\) for the starts in the statement, because \(\phi_1(x)=V^{-1/2}+o(1)\) there and each \(\phi_j\to V^{-1/2}\) in \(L^2\), all uniformly. It is bounded everywhere. By (3) of the main theorem, the eigenvalue exponent differs by \(o(1)\) from \(V^{-1}\sum_j(s_j-s_{j-1})\sum_{i:t_i\ge s_j}\operatorname{cap}(\widetilde K_i)\), equal to the exponent in (2). This justifies multitime factorization without assuming conditional independence of either path increments or rare remaining holes.

## 2. Regional representative count and continuum limit

Use the main theorem's finite atlas, grids of step \(h=cr/b_r\), and radius \(\rho=r(1-\zeta/b_r)\), with \(c>0\) and \(\zeta\ge0\) fixed. For region \(A_i\), test grid vacancies at its own deadline \(t_i\), and define representatives by the main theorem's earlier-vacant exclusion at distance \(r\), among grid sites of this region. We can use either the inner mesh (only centers in \(A_i\)) or the outer mesh (add coordinate halos of width \(O(h)\) so it is a \(C_0h\)-net of \(A_i\)). Chart pieces, halos, and grid labels are constructed as in the main theorem. Discarding all centers within \(2r\) of chart or region boundaries and within \(2r^{1/2}\) of the start changes the probability that a vacancy exists by \(o(1)\): the excluded fraction is \(o(1)\) by the tubular-neighborhood volume of the closed null boundary, the uniform mesh cell volume estimate, and the bound \(C e^{-\kappa_\rho t_i/V}\) on vacancy. All fixed \(x_i\) give \(h^{-d}e^{-\kappa_\rho t_i/V}=O(1)\). In retained interiors, local tests are entirely in the original chart and region. Equivalently one can count full representatives but omit their excluded centers; the same zero-count error bound applies.

Fix a mixed factorial moment, considering all the prescribed centers at their own deadlines. For a tuple separated by \(D\), temporarily test only finitely many local preceding offsets around each center. Apply (2) to all inclusion–exclusion terms. The local ball-capacity variation is identical in each cluster of tests to that in the main theorem: near each selected center the time factor is \(b_r+x_i\), with ratio to \(b_r\) tending to one. The probability of passing all finite representative tests, divided by \(\prod_{j} e^{-\kappa_\rho t_{i(j)}/V}\) for the centers \(j\) in regions \(i(j)\), tends uniformly to the product of those finite zero-cell probabilities. Removing the cutoff of local offsets has the same summable error as before. In fact (2), with one extra target at distance \(s\le r\) in the group at its same deadline, bounds the relative error for that test by \(C e^{-c b_r s/r}\) using the two-ball capacity increment. Thus the limiting product uses \(p_c(A_z)\) from the main theorem, where here \(A_z\) denotes the chart differential in an orthonormal frame.

For a near tuple there is zero contribution if representatives are within distance \(r\): within a region this follows from their definition, and across regions it cannot happen after retaining only interiors at distance \(>2r\) from region boundaries. Otherwise count the connected groups at distance \(D\) just as in the main theorem. Bound all vacancies in the tuple by requiring every ball to remain vacant until the **earliest** deadline among the regions. A nontrivial group has capacity greater than a single ball by a fixed positive fraction. Since all deadlines have leading clock \(b_r\), the same factor polynomial in \(L\) times \(\exp(-\delta b_r)\) proves a negligible total near contribution.

Riemann sums now give joint independent Poisson limits for the count vector, with mean in region \(i\) given by
\[
 \frac{e^{-x_i+\beta\zeta}}{V\Gamma_d}\,
       \frac1{c^d}\sum_j\int_{\mathrm{coordinate}(A_i\cap R_j)}
                                     p_c(A_z)\,d(\mathrm{coordinate}\ z).
\]
Here \(R_j\) are the atlas pieces. Boundary nullity justifies the Riemann sums and the inner/outer mesh choice has no effect on the limit. For the simultaneous zero-count event one may take factorial moments of the sum of the counts, which is asymptotically Poisson with mean the sum of the displayed means. If each region is covered at its deadline, its inner mesh is covered at radius \(r\). Conversely full coverage of each outer mesh at radius \(r-C_0h\) implies coverage of its region at radius \(r\). Let \(c\downarrow0\) in the two zero-count laws with \(\zeta=0,C_0c\), using the small-mesh hyperplane intensity (8) of the main theorem and the volume Jacobian. This proves (1); for the open convention use the deterministic sandwich by closed radii \(r\) and \(r(1-r)\).

Finally partition the manifold into any continuity region \(A\) and its complement. Their joint limiting times are independent Gumbels shifted by \(\log(v(A)/V)\), \(\log(1-v(A)/V)\) when both volumes are positive. Their limiting difference is nonzero almost surely. Therefore a scaled-vanishing-error approximate last point lies in the winning region with probability tending to one, by comparing the realized regional gap with the approximation error. After exponentiating the negatives of the limiting times they become independent exponentials with rates the two volume fractions: the argmin is independent of the minimum and distributed according to these fractions. This proves the claimed joint uniform-location and Gumbel convergence by testing continuity regions (zero-volume regions can be bounded by regions of arbitrarily small positive volume). No exact last-point uniqueness or pathwise identification between mesh representatives and connected continuum components is needed.

## The actual Brownian endpoint

The uniform spatial limit also holds for \(X(C_r(M))\), the position of the moving particle itself when coverage finishes. Choose a finite Borel partition of bounded arbitrarily small cell diameter, with boundary-null cells of positive volume, and let \(A_i\) be their closures. Passing from a cell to its closure does not change its cover time, since each fixed-time Brownian sausage is closed. The regional limit therefore applies to the \(A_i\) as well, even at their shared edges. A unique winning region occurs with probability tending to one, since the limiting joint cover times have no ties.

On that event, let \(A_i\) be the last region, \(C=C_r(M)\), and let \(s\uparrow C\) from above the other regional cover times. There is a point in \(A_i\) not yet covered at \(s\). It is covered by \(C\), so some \(X(u)\) with \(s<u\le C\) is at distance at most \(r\) from \(A_i\). Path continuity gives \(\operatorname{dist}(X(C),A_i)\le r\). Thus a representative of the winning cell is within its diameter plus \(r\) of the actual endpoint. The limiting winner has the cell-volume distribution and is independent of the limiting cover clock, by the independent exponential race above. Testing continuous functions and letting the partition diameter decrease proves that
\[
 \left(\frac{\kappa_r}{V}C_r(M)-b_r,\ X(C_r(M))\right)
\]
converges jointly to the standard Gumbel and an independent uniform-volume point of \(M\), uniformly over starting points. No exact last center is needed.
