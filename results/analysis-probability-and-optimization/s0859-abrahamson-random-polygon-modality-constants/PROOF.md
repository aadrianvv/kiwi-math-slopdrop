# The exact maximal modality of a Gaussian random polygon

**Scope and priority.** [Abrahamson, *On the modality of convex polygons*, DCG 5 (1990), Theorems 2 and 4](https://link.springer.com/content/pdf/10.1007/BF02187802.pdf#page=6) proved the order \(\log\log n/\log\log\log n\) of expected modality for a planar standard normal sample, disproving Aggarwal–Melville's proposed random unimodality in this model (and separately in the disk). No novelty is claimed for the order, the negative answer to unimodality, or antipodal ear witnesses. This companion to the [disk constant](abrahamson-disk-random-polygon-modality-sharp-constant.md) treats the Gaussian leading constant and convergence in probability. It concerns a fixed-size i.i.d. sample; there is no assertion for a nonspherical covariance.

For a hull vertex \(P\), count the local maxima of distances from \(P\) to the other vertices in polygon order, and denote the largest such count by \(M_n\). Ties have probability zero, and including the distances zero to \(P\) at each end of the sequence, or imposing a two-other-neighbor convention, changes the count by at most two.

**Theorem.** For the convex hull of \(n\) independent standard planar Gaussian points,
\[
 \frac{M_n\log\log\log n}{\log\log n}\ \longrightarrow\ \frac18
 \quad\text{in probability},\qquad
 \mathbb E M_n\sim \frac{\log\log n}{8\log\log\log n}.
\]
The two-sided Gaussian boundary has different angular and radial scales. A truncation by peak height is needed to prevent the scarce high peaks from spoiling the paired radial constraint on the remaining peaks.

## 1. Localization and exceptional-moment control

Define \(R\) by \(n e^{-R^2/2}=R\). Then \(R\sim\sqrt{2\log n}\); we prove \(M_n\sim(\log R)/(4\log\log R)\) in probability and mean. For each fixed \(B>0\), one can fix constants \(C,D\) so that, with probability \(1-O(R^{-B})\),
\[
 (R-u/R)B_2\ \subseteq\ K_n\ \subseteq\ (R+v/R)B_2,\qquad
 u=\log\log R+C,\quad v=D\log R,
 \tag{1}
\]
where \(B_2\) is the unit disk. The outer bound is the exact planar Gaussian radial tail: \(n\Pr(|X|>R+v/R)\le R e^{-v}\). For the inner bound, use a net of \(O(R^2)\) unit directions with mesh at most \(1/(4R^2)\). Require one point in every halfplane at support height \(R-(u-1)/R\). By the one-dimensional Gaussian tail bounds, each occupancy has expected count at least \(c e^u\); hence simultaneous occupancy fails with probability \(O(R^2\exp(-c e^u))\). On the outer event the support function has Lipschitz constant at most \(2R\), which transfers the net bound to all directions.

Let \(H_n\) count hull vertices. The same net with \(u_s=4\log R\) and only the auxiliary outer bound \(\max_i |X_i|\le2R\) gives the inner disk \(R-u_s/R\), with total failure at most \(O(R^2e^{-cR^4})+ne^{-2R^2}\). On the resulting event, \(H_n\) is bounded by the sample count outside that inner disk, whose binomial mean is at most \(CR^5\) and whose second moment is \(O(R^{10})\). On the exceptional event use \(H_n\le n\); both \(n^2 R^2e^{-cR^4}\) and \(n^3e^{-2R^2}=R^3e^{-R^2/2}\) tend to zero. Thus \(\mathbb E H_n^2=O(R^{10})\), and by Cauchy–Schwarz, (1) with \(B>12\) may be imposed at cost \(o(1)\) in \(\mathbb E M_n\).

If \(Q\) is a local distance maximum from \(P\), the direction \(N=(Q-P)/|Q-P|\) supports the hull at \(Q\): its scalar product with both neighboring edge directions from \(Q\) is negative by the squared-distance comparisons, and these edges generate a cone containing all polygon displacements from \(Q\). Any support normal at \(P\) consequently has scalar product at most zero with \(N\). On (1), put \(w=R(|Q|-R)\). The components of \(P,Q\) perpendicular to \(N\) coincide and have magnitude at most \(\sqrt{|Q|^2-(R-u/R)^2}\le C_1\sqrt{w+u}\). Each support normal at \(P\) lies within \(O(\sqrt{\log R}/R)\) of the radial direction of \(P\). The longitudinal component of \(P\) along \(N\) must be negative: if positive, the small perpendicular component and \(|P|\ge R-u/R\) make \(N\) almost parallel to the radial direction and give a strictly positive scalar product with the support normal. The longitudinal component of \(Q\) is at least \(R-u/R\). Thus both the center-based angular displacement of \(Q\) from the antipode of \(P\), and the \(P\)-based angle of \(Q-P\) from its inward radius, are \(O(\sqrt{w+u}/R)\).

## 2. Upper bound: low peaks require paired radial constraints

Fix \(\eta>0\) and a large constant \(A_0\) so that \(\eta(A_0+1/2)>1\). Call a site high if its centered radius exceeds \(R+A_0\log\log R/R\). On (1), all peaks of a given anchor lie in a centered angular window of length \(O(\sqrt{\log R}/R)\), so their high count is bounded by the maximum over \(O(R)\) deterministic windows of this width (enlarged by an absolute factor, centered on a mesh of order \(1/R\)). Each window has expected high-site count at most \(C(\log R)^{1/2-A_0}\), by the exact radial tail and independent uniform angle. The union bound and the binomial tail \((e\mu/j)^j\), with this mean upper bound \(\mu\), show that the maximum is less than \(\eta\log R/\log\log R\) with probability tending to one. The summed tail beyond the integer threshold is \(o(1)\): the bound there is \(R^{1-\eta(A_0+1/2)+o(1)}\) and successive ratios are at most \(e\mu/(j+1)=o(1)\).

For the remaining low maxima in (1), use coordinates centered at a sample anchor \(P\). All low angles are in a deterministic interval at \(P\) of length \(L=O(\sqrt{\log\log R}/R)\). Their distances from \(P\) are in an interval of length \(O(\log\log R/R)\) about \(|P|+R\): their centered radial displacement has this order, and the difference between \(|P|+|Q|\) and \(|P-Q|\) is at most \(CR\) times the squared centered antipodal angular deviation. All vertex distances from \(P\) are at most \(CR\).

The other hull vertices are angularly ordered about \(P\), since they lie in a halfplane through \(P\) and each positively cyclic triple has positive determinant. Between any consecutive *chosen* low maxima (whether or not higher maxima are skipped), there is an intermediate hull vertex of strictly smaller radius than both, at an intermediate angle. For endpoint radii \(r_1\le r_2\) and angular gap \(s\), the chord is no farther from \(P\) than the polygon on its intermediate rays by convexity. Its minimal radius is therefore strictly less than \(r_1\), which forces \(r_2\cos s<r_1\) by differentiating squared norm from the nearer endpoint. Also every point on the chord has radius at least \(r_1\cos(s/2)\), by projection on its angle bisector. It follows that **both** the later maximum and the selected local minimum have radii within \(CRs^2\) of the earlier maximum. This gives a factor \((CR)^2s^5\) per paired gap, including the angular interval of the intermediate minimum.

On (1), every chosen site has centered radius at least \(R-u/R\). The Gaussian density multiplied by \(n\) is thus at most \(CR\log R\); after writing the nonanchor sample sites in polar coordinates about \(P\), the density with Jacobian is at most \(CR^2\log R\). The expected number of eligible anchor labels is at most \(n\Pr(|X|\ge R-u/R)\le CR\log R\). For \(k\) low peaks, union bound over anchor, peak, and minimum labels, then integrate (\(n\) per chosen label has already been included in the densities). The angular integral for \(k\) ordered peak angles and their \(s_i^5\) factors is
\[
 \int_{\theta_1<\cdots<\theta_k\in I}\prod_{i<k}(\theta_{i+1}-\theta_i)^5\,d\theta
 =\frac{\Gamma(6)^{k-1} L^{6k-5}}{\Gamma(6k-4)}.
\]
This follows by integrating the \(k-1\) gaps and two end gaps over their simplex; there is no further ordering factorial. The first peak radius has interval length \(O(\log\log R/R)\), and successive two-radius integrals use the uniform bounds above (integrate backwards if needed). The resulting product before the gamma denominator is bounded by
\[
 (CR\log R)(CR^2\log R)^{2k-1}\frac{C\log\log R}{R}
 (CR)^{2k-2}\big(C\sqrt{\log\log R}/R\big)^{6k-5}.
\]
In particular the probability of at least \(k\) low peaks at some anchor, jointly with (1), is at most
\[
 \frac{C_*^k R(\log R)^{2k}(\log\log R)^{3k}}{\Gamma(6k-4)}.
 \tag{2}
\]
For \(k\sim\gamma\log R/\log\log R\), its logarithm is at most \((1-4\gamma+o(1))\log R\), and for \(\gamma>1/4\) the summed tails beyond that threshold are \(o(1)\) (successive ratios at most \(C_*(\log R)^2(\log\log R)^3/(6k-4)^6\)). Combine (1), (2), and the high count and send \(\gamma\) down to \(1/4\), \(\eta\) down to zero. This proves the probability and mean upper bounds.

## 3. Sharp lower bound: antipodal Gaussian ears and exact sample size

Fix \(k\sim\gamma\log R/\log\log R\), \(0<\gamma<1/4\). In one test orientation put
\[
 A=R-\frac{\log k}{R},\qquad \delta=\frac1k,\qquad P_0=(-A,0),\qquad \rho=2A.
\]
The right graph \(g(y)=-A+\sqrt{\rho^2-y^2}\) of the circle about \(P_0\), for \(|y|\le2\), satisfies \(g(y)=A+O(1/R)\), \(g'(y)=O(1/R)\), and \(g''(y)\) is negative with magnitude comparable to \(1/R\). For \(j=0,\ldots,2k+2\), set \(y_j=(j-k-1)\delta\); the \(j\)-th target box at right has \(|y-y_j|\le\epsilon\delta\) and radius from \(P_0\) within \(\epsilon\delta^2/R\) of \(\rho+(-1)^{j+1}a\delta^2/R\), with fixed absolute \(0<\epsilon\ll a\ll1\). The boxes are pairwise disjoint, have areas comparable to \(\delta^3/R\), and every point in them has centered radius \(A+O(1/R)\). Their Gaussian means at size \(n\) are therefore comparable to \(k\delta^3=k^{-2}\), since \(n\) times the density is comparable to \(Rk\).

If one point is placed in each box, consecutive secant slopes strictly decrease: for the base graph they decrease by at least \(c\delta/R\) by its second derivative and the comparable vertical gaps, whereas the perturbation of each point's horizontal position is \(O((a+\epsilon)\delta^2/R)\). Hence each consecutive secant supports the entire selected chain, and is of the form \(x=my+b\) with \(m=O(1/R)\), \(b=A+O(1/R)\). Its exterior side is within \(x\ge A-C_2(1+|y|)/R\) for a fixed sufficiently large \(C_2\). Use as right test region this latter set intersected with the radius-\(S\) disk, \(S=R+D_2\log R/R\), \(D_2\) a fixed sufficiently large constant. Its Gaussian mean is at most \(Ck\): for \(|y|\le S\), the horizontal threshold \(T=A-C_2(1+|y|)/R\) is at least \(R/2\) and \(n\overline\Phi(T)\le Ck e^{C_2|y|}\), using the one-dimensional Gaussian upper tail and \(R(R-T)=\log k+C_2(1+|y|)\). Integrate against the independent vertical normal density. Requiring no other points in the right region makes each consecutive secant an actual polygon edge whenever there are no sites outside \(S\).

The left test region is \(x\le-A+C_3/R\) in the same disk, with \(C_3>1\) fixed. Its Gaussian mean is at most \(Ck\) by the same normal tail. The anchor rectangle \(-A-1/R\le x\le-A,\ |y|\le\epsilon\delta\) lies in it and has Gaussian mean comparable to \(k\delta=1\). Require one anchor point and no other site in that region, giving a leftmost vertex \(P\). The alternating high target points are local distance maxima from \(P\). Around \(P_0\), their squared-distance gaps are bounded below by \(c a\delta^2\), after choosing \(\epsilon\ll a\). For neighboring selected points \(Q_j,Q_{j+1}\) the gap changes by \(-2(P-P_0)\cdot(Q_{j+1}-Q_j)\). Its vertical term is \(O(\epsilon\delta^2)\), and its horizontal term \(O(\delta/R^2)=o(\delta^2)\) since \(k/R^2\to0\) and each secant slope is \(O(1/R)\). Every odd index is internal, and there are at least \(k\) genuine peaks.

Both clipped test regions occupy centered angular windows of width \(O(\sqrt{\log R}/R)\) around their directions: on the right, combine \(x\le S-y^2/(2S)\) with the lower bound \(A-C_2(1+|y|)/R\) to get \(|y|\le C\sqrt{\log R}\), \(x\ge R/2\); the left follows the same way. All target and anchor boxes are strictly inside the radius-\(S\) disk for large \(n\). There are therefore \(m\asymp R/\sqrt{\log R}\) spatially disjoint rotated antipodal test pairs.

Finally use a Gaussian space-time Poisson process of intensity \(dt\) times the Gaussian probability. Set \(n_\pm=n(1\pm n^{-1/4})\). In each pair, require one point in each prescribed box by \(n_-\), exactly one in that box up to \(n_+\), and no other test-region site up to \(n_+\). For a box of Gaussian probability \(p\) the cell factor is \(n_-p\exp(-n_+p)\). Independence of counts and the mean bounds give probability per pair at least
\[
 e^{-O(k)}(c/k^2)^{2k+3}=\exp[-4k\log k-O(k+\log k)].
\]
The independent trials have \(m\) times this probability at least \(\exp[(1-4\gamma+o(1))\log R]\to\infty\). With probability tending to one there is a successful pair, no point outside \(S\) by \(n_+\) (its expected count is \(O(R^{1-D_2})\)), and the two Poisson counts satisfy \(N_{n_-}\le n\le N_{n_+}\) by concentration. The first \(n\) arrivals have exactly the i.i.d. law and the successful witness is preserved throughout this interval of sample sizes. This proves the lower probability and mean bounds on taking \(\gamma\uparrow1/4\). Conditioning on exactly \(n\) points directly would not justify this step at the Gaussian scale.
