# Sharp Hausdorff error of Voronoi reconstruction: smooth bodies and polyhedral tangent cones

Research manuscript. Independently checked internally; not externally refereed.

Let \(d\ge2\). Let \(K\) be compact with nonempty interior, and either the closure of a bounded domain with compact \(C^1\) boundary (with its usual one-sided local interior), or a full-dimensional convex polytope. Color every point of a homogeneous Poisson process of intensity \(\lambda\) red in \(K\), blue outside \(K\), and let \(U_\lambda\) be the union of the closed Voronoi cells of red nuclei. The point process may be on all of \(\mathbb R^d\), or restricted to a bounded sampling window \(W\) containing a fixed neighborhood of \(K\). Write \(\kappa_d=|B(0,1)|\) and \(a_\lambda=(\log\lambda/\lambda)^{1/d}\).

**Theorem.** Both \(d_H(K,U_\lambda)/a_\lambda\) and \(d_H(\partial K,\partial U_\lambda)/a_\lambda\) converge in probability to \(c(K)\). With the nested Poisson coupling over all \(\lambda\), both limits hold almost surely. For a compact \(C^1\) boundary,
\[
c(K)=c_0=\Big(\frac{d-1}{d\kappa_d}\Big)^{1/d}.
\]
For a full-dimensional convex polytope,
\[
c(K)^d
 =\max\left\{\frac{d-1}{d\kappa_d},
       \ \max_{F\ {\rm proper\ nonempty\ face}}
             \frac{\dim F}{d\,v(C_F)}\right\},                  \tag{1}
\]
where \(C_F\) is the tangent cone with vertex translated to zero at any relative-interior point of \(F\), and
\[
v(C)=|S_C|,\qquad
S_C=\bigcup_{\substack{y\in C\\ |y|<1}}
        B\bigl(y,\operatorname{dist}(y,C^c)\bigr).              \tag{2}
\]
Here the balls are open; a radius-zero ball is empty. The set \(S_C\) is bounded, convex, and has positive volume. All polygons have the same \(c_0\) as the smooth case; in every \(d\ge3\) shallow-angle ridges can make \(c(K)\) arbitrarily large. For \(n\) independent uniform sample points in \(W\), both errors divided by \((|W|\log n/n)^{1/d}\) have the same limit, almost surely for a nested sample.

**Prior and exact comparison.** Heveling–Reitzner posed the Hausdorff approximation problem in [Ann. Appl. Probab. 2009, §1 near its end](https://arxiv.org/pdf/0906.4238#page=4). [Calka–Chenavier, Extremes 2014, Corollary 2](https://www-lmpa.univ-littoral.fr/~chenavier/A1_radii.pdf) gave a nonsharp upper bound via circumradii. [Lachièze-Rey–Vega, arXiv:1501.04724v3, §2.2, Theorem 4](https://arxiv.org/pdf/1501.04724#page=25) proved upper and lower order bounds for both metrics for broad regular/fractal classes, with generally different constants. Their [Remark 10](https://arxiv.org/pdf/1501.04724#page=28) gives the larger smooth sample-only constant \((2(d-1)/(d\kappa_d))^{1/d}\) for \(d_H(K,K\cap\mathcal P_\lambda)\), and asks whether the reconstruction improves upon it. The first assertion here gives the exact improvement factor \(2^{-1/d}\) for their \(C^2\) class, and applies with \(C^1\) boundary. The polyhedral formula concerns a different geometric obstruction than largest circumradius, smallest-cell extremes, or sample-only Euclidean coverage.

## 1. True-distance shells and the universal outward constant

Write \(\sigma(x)=\operatorname{dist}(x,K)-\operatorname{dist}(x,K^c)\). Exterior and interior distance-\(r\) shells are \(\{\sigma=\pm r\}\). In either class of \(K\), a tube of width \(O(r)\) around its boundary has volume \(O(r)\), by finitely many Lipschitz graph patches. Thus, for fixed \(0<\eta<1\), both shells together have an \(\eta r\)-net of \(O_\eta(r^{-(d-1)})\) points: use a maximal separated set and disjoint balls in the tube.

Any point on a shell having a wrong-color nearest nucleus, including ties, has an empty full open \(r\)-ball. The wrong-color nucleus cannot be at less than its distance to the opposite color region, hence no point of either color can be nearer. A net point at distance at most \(\eta r\) then has an empty \((1-\eta)r\)-ball. In particular the probability of any wrong-colored nearest nucleus on either shell is at most
\[
C_\eta r^{-(d-1)}\exp[-\lambda\kappa_d(1-\eta)^d r^d].           \tag{3}
\]
All these net balls are in \(W\) if a window is used and \(r\) is small.

Correct shells protect the entire two sides outside the tube. If any point of \(\{\sigma\ge r\}\) belongs to a red closed cell, the segment to its red nucleus remains in that cell and crosses the positive shell, a contradiction. The same reasoning on a blue cell applies in \(\{\sigma\le-r\}\). If no blue nucleus is nearest at a point, that point is interior to \(U_\lambda\): distances to the two locally finite color classes have strict gap there. Consequently the event in (3) not occurring gives
\[
U_\lambda\subset \{\sigma<r\},\qquad
\{\sigma\le-r\}\subset {\rm int}\,U_\lambda,\qquad
\sup_{z\in\partial U_\lambda}\operatorname{dist}(z,\partial K)
 \le r.                                                        \tag{4}
\]
In particular \(U_\lambda\) is bounded, even when constructed from a finite window; it is a finite union of closed cells, since there are finitely many red nuclei. The probability no red nucleus exists tends to zero exponentially. At \(r=c\,a_\lambda\) for any \(c>c_0\), choose \(\eta\) small so that (3) tends to zero by a polynomial margin.

For the matching outward lower bound, take a fixed small smooth boundary patch, or the relative interior of any facet of a polytope. With outward normal \(n(x)\), use exterior points \(z_x=x+r n(x)\). For a \(C^1\) boundary their exterior depths are \((1-o(1))r\) uniformly; on a flat facet of a convex polytope the depth is exactly \(r\). For each fixed small \(\eta>0\), the ball \(B(z_x,(1+\eta)r)\) contains an interior witness ball of radius \(c_\eta r\) uniformly on the patch. For example take it near \(x-(\eta/4)rn(x)\), using uniform tangent-plane approximation (or the flat facet). Hence
\[
\mathbb P\bigl(\text{no blue in } B(z_x,(1+\eta)r),
                \text{ some red in the witness ball}\bigr)
 \ge e^{-\lambda\kappa_d(1+\eta)^d r^d}
       (1-e^{-b_\eta\lambda r^d}).                              \tag{5}
\]
On this event \(z_x\) is strictly red. Choose \(\asymp r^{-(d-1)}\) boundary base points separated by \(10r\) on the patch; the event neighborhoods are disjoint even after the normal shifts by \(r\). For \(r=c\,a_\lambda\) with \(c<c_0\) and \(\eta\) sufficiently small, the expected number of successful independent trials grows as a positive power of \(\lambda\) up to a logarithm. Hence the failure probability is stretched-exponentially small. This proves the lower outward deviation for \(d_H(K,U_\lambda)\).

For \(\partial U_\lambda\) as well, take \(c<c_0\) close enough to \(c_0\) that \(2c>c_0\). Combining (4) at a slightly larger threshold than \(c_0a_\lambda\) with (5), some point \(x+r n(x)\) is red and \(x+2r n(x)\) is strictly outside \(U_\lambda\). Along this segment there is a boundary point at distance at least \((1-o(1))r\) from \(\partial K\). For convex facets the distance is precisely the normal displacement. For the \(C^1\) case, on any compact \(C^1\) boundary presented in tangent coordinates at \(x\), the local graph has height \(o(s)\) uniformly within tangent radius \(O(s)\), by compactness and continuity of the normal. Any point nearer to \(x+t n(x)\) than distance \(t\) has tangential coordinate at most \(t\); its vertical coordinate is \(o(t)\). This yields depth \((1-o(1))t\) for all \(t\in[r,2r]\); the same argument with the inward normal gives the corresponding interior depth. Thus the outward lower argument proves the constant \(c_0\) for both metrics even without convexity.

## 2. Reverse error for a \(C^1\) boundary

Fix \(c>c_0\) and put \(r=c\,a_\lambda\). Choose \(c'\) strictly between \(c_0\) and \(c\). Apply (4) with threshold \(c'a_\lambda\). For every \(x\in\partial K\), the inward and outward normal points at distance \(r\) from \(x\) have true depths \((1-o(1))r>c'a_\lambda\) and so lie strictly on opposite sides of \(\partial U_\lambda\). The segment between them is in \(\overline B(x,r)\), establishing the reverse boundary bound.

Any \(x\in K\) with depth at least \(c'a_\lambda\) is already in \(U_\lambda\). Otherwise choose a nearest boundary point \(p\); if \(x\ne p\), first-order minimization on the \(C^1\) boundary gives \(x=p-s n(p)\) where \(s=\operatorname{dist}(x,\partial K)\). The sign is inward because the segment from \(p\) to \(x\) cannot meet the boundary again and starts on the interior side. The strictly correct point \(p-r n(p)\) is at distance \(r-s\le r\) from \(x\). This proves the reverse set bound and gives \(c(K)=c_0\).

## 3. Reverse holes near polytope faces

Let \(K=\{x:n_i\cdot x\le b_i,\ 1\le i\le M\}\) be a facet presentation with unit normals. For a proper cone \(C=C_F\), put \(t_C(y)=\operatorname{dist}(y,C^c)\) for all \(y\in\mathbb R^d\) (zero on the exterior). On \(C\) this is the minimum of the nonnegative slacks of its unit-normal inequalities and hence is concave. From that concavity and convexity of \(C\cap B(0,1)\), the union \(S_C\) in (2) is convex: convex combinations of points strictly inside their respective balls remain strictly inside the ball about the combined center. It is open, nonempty, full-dimensional, and lies in \(C\cap B(0,2)\), since \(0\in\partial C\). In particular its boundary has zero volume.

**Upper bound.** Use (4) with \(r=c\,a_\lambda\) for \(c>c(K)\) in (1). Any \(x\in K\) whose open \(r\)-ball misses \(U_\lambda\) and with \(\operatorname{dist}(x,U_\lambda)>r\) must lie within depth \(r\) of \(\partial K\). For these centers sort into finitely many patterns
\[
I(x)=\{i:b_i-n_i\cdot x\le4r\},
\qquad F_I=K\cap\bigcap_{i\in I}\{n_i\cdot x=b_i\}.
\]
The pattern is nonempty, since the depth is the minimum of the unit-normal slacks. For all small \(r\), \(F_I\) is nonempty and \(\operatorname{dist}(x,F_I)\le C_Kr\). To see both facts, express \(x\) as a convex combination of vertices. Every vertex not in \(F_I\) contributes at least the smallest positive facet–vertex slack to the sum of the \(I\)-slacks, while the latter sum at \(x\) is \(O_K(r)\). The total mass off \(F_I\) is \(O_K(r)<1\); dropping it and renormalizing gives a point in \(F_I\) within \(O_K(r)\) of \(x\).

For all \(|z|<2r\) with \(z\in C_{F_I}\), \(x+z\in K\): the near facets cannot be violated by a displacement in this cone, and all other slacks at \(x\) exceed \(4r\). The cone may obey more facet constraints than the near list, which only makes the inclusion easier. For \(0<r'\le r\), any red nucleus in \(x+r'S_{C_{F_I}}\) would then be in an open ball \(B(x+r'y,r't_{C_{F_I}}(y))\subset K\) for some \(|y|<1\). This red nucleus is strictly closer to \(x+r'y\) than any blue nucleus. In particular \(\operatorname{dist}(x,U_\lambda)>r'\) would be impossible. Thus the translated \(S_C\) is a necessary red-void region.

The centers of one pattern lie in an \(O_K(r)\)-tube of its \(m\)-dimensional face, and have an \(\eta r\)-net with centers in the pattern and of size \(O_{K,\eta}(r^{-m})\), by ambient packing volume \(O(r^{d-m})\). If any center has \(\operatorname{dist}(x,U_\lambda)>r\), some net center has distance \(>(1-\eta)r\) by the distance function's Lipschitz bound. The probability of this for the pattern is at most
\[
C_{K,\eta}r^{-m}
       \exp[-\lambda\,((1-\eta)r)^d\, v(C_{F_I})].               \tag{6}
\]
For each pattern this decays by a polynomial margin at the chosen \(c\) and sufficiently small \(\eta\). This proves the set upper bound. For a true boundary point \(x\in\partial K\) outside \(U_\lambda\), distance to \(\partial U_\lambda\) equals distance to \(U_\lambda\). For \(x\in U_\lambda\), take any exterior supporting normal \(n\) of \(K\) at \(x\); \(x+r n\) is on the correctly classified exterior shell, and the intervening segment crosses \(\partial U_\lambda\) at distance at most \(r\) from \(x\). Together with (4), this proves the boundary upper bound.

**Matching lower bound for a positive-dimensional face.** Choose a fixed compact patch with nonempty relative interior in \({\rm relint}\,F\). In a uniformly sized neighborhood of each of its points \(x\), the body is exactly \(x+C_F\). For \(C=C_F\) and small \(\eta>0\) put
\[
S_C^\eta=C\cap
  \bigcup_{|y|\le1} B\bigl(y,t_C(y)+\eta\bigr).
\]
Then \(|S_C^\eta|\downarrow |S_C|\) as \(\eta\downarrow0\). Indeed any point in the intersection of these decreasing sets lies in \(C\) and has distance at most \(t_C(y)\) to some \(|y|\le1\), by compactness of the centers. For \(y\notin C\) this is impossible; for \(y\in C\) the resulting closed ball, even if tangent or centered at \(|y|=1\), belongs to \(\overline S_C\). The latter assertion follows by approximating \(y\) by centers in \({\rm int}(C)\cap B(0,1)\) and using continuity of the radii; for positive radii approximate points strictly inside the balls first. The remaining boundary is null by convexity proved above.

Require no red nuclei in \(x+rS_C^{2\eta}\). Also use a finite \(\eta/4\)-net of \(y\) in \(\overline B(0,1)\); for each net point choose a small open blue witness ball contained in \(C^c\) within distance \(t_C(y)+\eta/2\) of \(y\) (take a point of the open complement near the distance infimum and a sufficiently small ball about it). These finitely many balls have fixed positive volumes before scaling. If all translated, scaled witness balls contain a blue point, then every \(x+ry\), \(|y|\le1\), has a blue point at distance at most \(r(t_C(y)+\eta)\), by the Lipschitz bound for \(t_C\). Any red point this close would belong to \(x+r S_C^{2\eta}\), using the exact local cone representation. Thus the whole closed \(r\)-ball misses \(U_\lambda\), with strict color comparison. The required events are measurable within a ball \(B(x,4r)\), say for \(\eta<1/4\). Their joint probability is at least
\[
\exp[-\lambda r^d|S_C^{2\eta}|]\bigl(1-O_\eta(e^{-b_\eta\lambda r^d})\bigr),\qquad b_\eta>0,       \tag{7}
\]
by independence of red and blue restrictions and a finite union bound for blue witnesses.

There are \(\asymp r^{-m}\) independent sites on the patch by spacing. Taking \(r=c\,a_\lambda\) with \(c^d<m/(d v(C))\) and then \(\eta\) small, (7) gives a stretched-exponentially small failure probability. It proves both reverse error lower bounds at that face; outside a nonempty closed \(U_\lambda\) the nearest point is on its boundary. This proves (1) together with the outward mechanism. Vertices have \(m=0\) and introduce no extra leading logarithmic term. For a halfspace cone, the closed unit ball centered at the inward unit normal belongs to \(\overline S_C\), whence \(v(C)\ge\kappa_d\). This accounts for all positive-dimensional faces of a polygon. For a ridge with angle \(\vartheta\), \(C\) is a planar wedge times \(\mathbb R^{d-2}\) and \(v(C)\le |C\cap B(0,2)|=2^d\kappa_d\vartheta/(2\pi)\). A planar triangle with such a corner times a \((d-2)\)-box gives the asserted arbitrarily large constants for \(d\ge3\).

## 4. Coupling, almost-sure limits, and binomial samples

For a single \(\lambda\), estimates (3), (5), (6), and (7) give the claimed probability limits. The lower failures are stretched-exponential (except the separate upper event used to cross the exterior normal, whose failure is polynomial). In the nested coupling use a single Poisson process on space times \([0,\infty)\) of intensity \(dx\,dt\), retaining all marks through time \(\lambda\).

For any strict target constants above and below the claimed limit, take geometric times \(\lambda_j=(1+\varepsilon)^j\) with \(\varepsilon>0\) sufficiently small. For each upper bound on the entire interval use its smaller radius \(c\,a_{\lambda_{j+1}}\). Any upper failure at that radius during the interval implies one of the deterministic empty regions in (3) or (6) was already empty at \(\lambda_j\). The exponents still have a strict margin, since using \(\lambda_j\) instead of \(\lambda_{j+1}\) changes their coefficient by \(1/(1+\varepsilon)\). In the smooth reverse argument use a slightly smaller shell threshold than the target radius as in §2; a strict margin remains. For lower bounds use the larger radius \(c\,a_{\lambda_j}\), require all prescribed presences at \(\lambda_j\) and absences at \(\lambda_{j+1}\). These depend on disjoint colors, and independence across sites is unchanged. The exponent coefficient of absence is now multiplied by \(1+\varepsilon\), again preserving a strict margin when the ratio is sufficiently close to one. The exterior-normal boundary crossing uses the already established uniform shell upper estimate. The upper failure probabilities now form summable geometric tails in \(j\), and the lower failures are summable as well. Borel–Cantelli and a countable sequence of strict target constants prove both almost-sure limits through all real \(\lambda\). No monotonicity of the estimator itself is assumed.

For a bounded window \(W\), arrivals have total rate \(|W|\), their spatial positions are an independent uniform sequence, and the time of the \(n\)-th arrival divided by \(n/|W|\) tends almost surely to one. Evaluate the coupled limits at these arrival times to get the stated binomial law. All geometric certificates used only a vanishing neighborhood of \(K\), so restricting to such a window never removed a requisite ball.
