# The sharp almost-sure Hausdorff scale of inscribed random hulls

**The question.** Schneider's [*Discrete aspects of stochastic geometry*, Handbook Problem 12.1.4, pp. 9–10](https://home.mathematik.uni-freiburg.de/rschnei/Handbook.Schneider.pdf#page=9) asks for the sharp **almost-sure** Hausdorff limit when iid points are sampled on a \(C^3_+\) convex boundary with continuous positive area density. The constant was established in probability by [Glasauer–Schneider, Forum Math. 8 (1996), Theorem 4](https://www.tha.de/~glasauer/publ/glasschn.pdf#page=3) for \(C^1\) densities; they credit the planar almost-sure case to Schneider and the curvature-metric covering comparison to Gruber. [Prochno–Schütt–Sonnleitner–Werner (2025), introduction and Proposition 1](https://link.springer.com/article/10.1007/s00208-025-03186-7) retain this convergence-in-probability distinction and obtain the sharp expectation. The original positive-curvature almost-sure boundary formula also follows from [Penrose–Yang, *Random coverage of a manifold with boundary* (2025), Theorem 2.6](https://arxiv.org/html/2509.19278v1#S2.SS2), via Glasauer–Schneider's second-fundamental-form metric comparison; see the priority note below. The contribution here is a direct cap-occupancy proof for **any \(C^2\) convex boundary, including flat regions**, together with arbitrary power behavior of interior densities near the boundary and exact macroscopic tail exponents.

## 1. Statement

Let \(K\subset\mathbb R^d\), \(d\ge2\), be a full-dimensional convex body with \(C^2\) boundary (not necessarily strictly convex), let \(m=d-1\), and let \(\kappa\) denote Gauss–Kronecker curvature. Write \(X_1,X_2,\ldots\) for iid samples with probability law \(\mu\), \(P_n=\operatorname{conv}(X_1,\ldots,X_n)\), and \(D_n=d_H(P_n,K)\). We consider either:
- **Surface:** \(\mu\) has continuous positive area density \(g\) on \(\partial K\). Set \(\alpha=m/2\) and \(a(x)=2^{m/2}\kappa_m\,g(x)/\sqrt{\kappa(x)}\), where \(\kappa_m\) denotes the volume of the unit \(m\)-ball.
- **Interior:** \(\mu\) is absolutely continuous on \(K\) and its volume density in the inward normal collar has the form \(r^\beta(g(x)+o(1))\), uniformly in the boundary footpoint \(x\) as the inward distance \(r\downarrow0\), where \(\beta>-1\) and \(g\) is continuous and positive. Here
\[
 \alpha=m/2+\beta+1,\qquad
 a(x)=2^{m/2}\kappa_m B(\beta+1,m/2+1)\frac{g(x)}{\sqrt{\kappa(x)}} .
\]
No positive-density or smoothness condition is imposed away from that collar.

In both cases set \(a(x)=+\infty\) when \(\kappa(x)=0\). Let \(a_*=\min_{\partial K}a(x)\) and \(\gamma=m/(2\alpha)\). There is a point with positive curvature: an enclosing sphere centered at an interior point and tangent at a farthest boundary point gives there a quadratic lower bound by the sphere's tangent graph. Since \(g\) is positive and continuous, \(a_*>0\) is finite and attained, by maximizing \(\sqrt\kappa/g\). Define
\[
 w_n(s)=\left(\frac{s\log n}{n a_*}\right)^{1/\alpha}\qquad(s>0).
\]
Then almost surely \(D_n/w_n(\gamma)\to1\). The following distinguish the two sides without asserting second-order (Gumbel) centering:
\[
\begin{split}
 \mathbb P(D_n>w_n(s))&=n^{-(s-\gamma)+o(1)}, &&s>\gamma,\\
 \mathbb P(D_n\le w_n(s))&=\exp[-n^{\gamma-s+o(1)}], &&0<s<\gamma .
\end{split} \tag{1}
\]
For the surface case \(\gamma=1\), so the almost-sure constant is exactly
\[
 \lim_{n\to\infty}(n/\log n)^{2/(d-1)}D_n
 =\frac12\left(\frac{1}{\kappa_{d-1}}\max_{x\in\partial K}\frac{\sqrt{\kappa(x)}}{g(x)}\right)^{2/(d-1)} .
\]
For uniform volume sampling \(\beta=0,\ g=1/|K|\) and \(\gamma=(d-1)/(d+1)\).

## 2. Local masses and a net that works at flat contacts

For \(x\in\partial K\), denote its exterior unit normal by \(u_x\), and write \(C(x,h)=\{y\in K:u_x\cdot(x-y)<h\}\) for its open cap of height \(h\). In tangent coordinates \(z\in u_x^\perp\) centered at \(x\) the boundary is \(Y_x(z)=x+z-f_x(z)u_x\). There is a uniform neighborhood in these coordinates, and \(f_x(z)=\frac12 z^\top A_x z+o(|z|^2)\) uniformly, where \(A_x\) is the positive semidefinite second fundamental matrix with determinant \(\kappa(x)\). This follows from the compact \(C^2\) atlas (or the uniform modulus of continuity of the tangent graph Hessians). For the volume calculation, use inward normal coordinates \(y=Y_x(z)-r u_{Y_x(z)}\) on a uniform normal collar, which exists for the compact \(C^2\) hypersurface. The normal depth is \(f_x(z)+r\,u_x\cdot u_{Y_x(z)}\), with \(u_x\cdot u_{Y_x(z)}=1+o(1)\) as \(z\to0\), and the volume element is \((1+o(1))\,dz\,dr\) as \((z,r)\to0\), uniformly. The area element on the boundary is likewise \((1+o(1))\,dz\).

On a compact patch \(U\) where \(A_x\) is positive definite uniformly, each \(x\) has that supporting plane's unique contact: a second contact would give a boundary segment from \(x\) in the plane, impossible by the positive tangent Hessian. Compactness then says every sufficiently shallow cap at \(x\in U\) lies in the tangent-graph neighborhood, uniformly after choosing \(U\) closed in the positive-curvature locus. Indeed otherwise convergent sequences of contacts and cap points would produce a second contact. The local quadratic lower bound gives \(|y-x|=O(\sqrt h)\) on the whole cap. In the volume case the distance to the boundary of a cap point is at most its distance to the supporting plane, hence at most \(h\); its boundary footpoint is also in the given tangent graph neighborhood.

The change \(z=\sqrt h\,v\) now shows, uniformly for \(x\in U\),
\[
 \mu(C(x,h))=(a(x)+o(1))h^\alpha. \tag{2}
\]
The surface coefficient is the volume of \(\{z:z^\top A_x z/2<1\}\) times \(g(x)\). For volume integrate the collar variable first: \(0<r<(h-f_x(z))/(u_x\cdot u_{Y_x(z)})\) when \(f_x(z)<h\). Since \(\beta+1>0\), this integration gives the factor \((h-f_x(z))_+^{\beta+1}/(\beta+1)\) times a uniform \(1+o(1)\) and \(g(x)\). Rescaling the tangent ellipsoid, equivalently integrating its cross sections at collar depth \(r\) with weight \(r^\beta\), gives \(2^{m/2}\kappa_m B(\beta+1,m/2+1)/\sqrt{\det A_x}\). This also justifies the formula for \(-1<\beta<0\), without a pointwise domination issue at the boundary.

For upper bounds we need only small subsets of caps even at points with \(A_x\) singular. Fix \(\varepsilon>0\). Replace \(f_x(z)\) by the upper quadratic \(z^\top(A_x+\varepsilon I)z/2\), which dominates it locally for small \(|z|\) uniformly in \(x\). Take the surface patch given by this quadratic being \(<h\), or the interior patch in normal coordinates with \(r\ge0\) and this quadratic plus \(r<h\). Denote the resulting patch by \(E_\varepsilon(x,h)\). It lies in \(C(x,h)\) because \(u_x\cdot u_{Y_x(z)}\le1\), and has diameter or distance from \(x\) at most \(O_\varepsilon(\sqrt h)\). The same computation gives the uniform patch mass
\[
 \mu(E_\varepsilon(x,h))=(a_\varepsilon(x)+o(1))h^\alpha, \tag{3}
\]
with \(\sqrt{\det(A_x+\varepsilon I)}\) in place of \(\sqrt{\kappa(x)}\). Let \(a_{\varepsilon,*}=\min_x a_\varepsilon(x)\). As \(\varepsilon\downarrow0\), \(a_{\varepsilon,*}\to a_*\): equivalently maximize \(\sqrt{\det(A_x+\varepsilon I)}/g(x)\), which converges uniformly to \(\sqrt{\kappa(x)}/g(x)\).

For any fixed \(0<\eta<1\), there is a net of \(O_{\varepsilon,\eta}(h^{-m/2})\) boundary points \(x'\) such that **every** actual cap \(C(x,h)\) contains \(E_\varepsilon(x',(1-\eta)h)\) for some net point. Indeed the boundary has nets of that size with mesh \(c_{\varepsilon,\eta}\sqrt h\) by its finite smooth atlas. If \(y\) is in the smaller patch, then
\[
 u_x\cdot(x-y)
 =u_{x'}\cdot(x'-y)+u_x\cdot(x-x')+(u_x-u_{x'})\cdot(x'-y).
\]
The second term is \(O(|x-x'|^2)\) by the uniform tangent graph; the third is \(O_\varepsilon(|x-x'|\sqrt h)\) by the Lipschitz normal field. Choose the mesh constant so their total is at most \(\eta h\). This settles the net size with the necessary **square-root**, not height, mesh. It does not assume the entire cap at a flat contact is small.

Conversely, for any \(\eta>0\) there is a compact positive-curvature patch with nonempty relative interior where \(a(x)\le(1+\eta)a_*\), by continuity near a minimizing point. By packing in a coordinate cube there, choose \(\asymp_\eta h^{-m/2}\) centers separated by a sufficiently large fixed multiple of \(\sqrt h\). The actual caps at those centers are pairwise disjoint by the localization bound used in (2). Their masses are at most \(((1+\eta)a_*+o(1))h^\alpha\).

## 3. Occupancy tails and almost-sure interpolation

By the support-function formula for Hausdorff distance, an empty open cap at height \(h\) means \(D_n\ge h\), and \(D_n\ge h\) gives such an empty cap. Strict and weak probabilities below can always be compared at \(w_n(s\pm\zeta)\) and then \(\zeta\downarrow0\); this avoids any need to discuss equality events.

At \(h=w_n(s)\), the two collections in §2 have cardinality \(n^{\gamma+o(1)}\) (the net is only needed with this as upper bound). By making \(\varepsilon,\eta\) small, the net patches have \(n\)-times their masses at least \(s(1-o_{\varepsilon,\eta}(1)+o_n(1))\log n\). The disjoint actual cap family has \(n\)-times its masses at most \(s(1+\eta+o_n(1))\log n\). Their masses are all \(O(\log n/n)\), so the one-cap emptiness probabilities are \(\exp(-np+o(1))\) uniformly.

For \(s>\gamma\), the union bound on the smaller net patches gives an upper probability \(n^{\gamma-s+o(1)}\), in the sense of the upper logarithmic exponent, by taking the parameters small. For the reverse bound use the disjoint actual caps. The total number \(Z\) of empty caps satisfies \(\mathbb E Z\ge n^{\gamma-s(1+\eta)+o(1)}\), and its distinct indicators have nonpositive covariance: \((1-p_i-p_j)^n\le (1-p_i)^n(1-p_j)^n\). Hence
\(\mathbb P(Z>0)\ge \mathbb E Z/(1+\mathbb E Z)\) by Cauchy–Schwarz and \(\mathbb E Z^2\le \mathbb E Z+(\mathbb E Z)^2\). This implies the matching lower exponent after letting \(\eta\downarrow0\).

For \(0<s<\gamma\), Poissonize first with \(\lambda_+=n(1+1/\log n)\) iid samples. Disjoint cap counts are independent, so the probability that **all** actual disjoint caps are hit is at most \(\exp[-\sum_i\exp(-\lambda_+p_i)]\), at most \(\exp[-n^{\gamma-s(1+\eta)+o(1)}]\). The event of all hits is increasing in sample size; its fixed-\(n\) probability is at most the Poisson probability divided by \(\mathbb P(\operatorname{Poi}(\lambda_+)\ge n)=1-o(1)\). Introduce a slightly larger height if needed for the weak event \(D_n\le h\).

In the other direction use \(\lambda_-=n(1-1/\log n)\) and the net patches. Having all net patches hit implies \(D_n<h\). Their hit events are positively associated: partition \(K\) into the finitely many Boolean atoms of the patches, whose Poisson counts are independent; the hit events are increasing in these counts, so the product inequality follows from Harris's inequality for independent variables. Thus the probability of all hits is at least \(\prod_i(1-e^{-\lambda_-p_i})\), which is at least \(\exp[-n^{\gamma-s(1-o_{\varepsilon,\eta}(1))+o(1)}]\) by (3) and \(-\log(1-z)\le2z\) for small \(z\). For fixed \(n\) subtract at most \(\mathbb P(\operatorname{Poi}(\lambda_-)>n)\le \exp[-c n/(\log n)^2]\) by monotone coupling and the Poisson Chernoff bound. This error is negligible: \(\gamma\le1\), \(s>0\), and the net parameters may be chosen so that the exponent in the lower probability is strictly less than 1. Sending all fixed net and patch tolerances to zero proves the second line of (1).

Finally for any fixed \(b>1\) and \(0<s_-<\gamma<s_+\), the preceding bounds along \(n_j=\lfloor b^j\rfloor\) are summable, so almost surely \(w_{n_j}(s_-)<D_{n_j}<w_{n_j}(s_+)\) eventually. The sequence \(D_n\) is decreasing for nested samples, while \(w_{n_{j+1}}(s)/w_{n_j}(s)\to b^{-1/\alpha}\). Hence interpolation bounds the full normalized liminf and limsup by factors \(b^{-1/\alpha}\) and \(b^{1/\alpha}\) times the two scale constants. Taking a countable sequence \(b\downarrow1\), \(s_-\uparrow\gamma\), \(s_+\downarrow\gamma\) proves the limit.

**Priority and related results.** The stochastic covering theorem of Janson is already used in the Glasauer–Schneider proof in probability; the boundary Hausdorff constant itself is not new. For everywhere positive curvature, take the second fundamental form \(A\) on the boundary as a Riemannian metric; its metric volume form is \(\sqrt\kappa\,dS\). Glasauer–Schneider Lemma 2 compares Hausdorff error asymptotically to half the squared covering radius in this metric. For a smooth positive definite metric on a closed manifold, a smooth Nash embedding realizes it as an embedded induced metric and Penrose–Yang Theorem 2.6 applies with empty boundary and sample density \(g/\sqrt\kappa\) (or the density in the approximating metric). For a merely continuous positive definite \(A\), approximate it uniformly in relative quadratic form by smooth metrics on the compatible smooth structure. The corresponding distances are multiplicatively \(1+o(1)\) close, as are the metric volume densities and hence their minimum sampling densities. Apply their theorem separately to the countably many approximating metrics and let the error go to zero. This gives the classical positive-curvature case of the stated almost-sure limit as a prior implication, though that metric approach does not directly apply to a degenerate second fundamental form or the volume-collar samples. Calka–Yukich's [2023 abstract](https://web.math.pmf.unizg.hr/paagrv/application/files/6416/9740/8641/Dubrovnik_2023_BOA_final.pdf#page=14) and [Calka's 2025 slides](https://www.college-de-france.fr/sites/default/files/media/document/2025-02/Anantharaman-2024-2025_Colloque-Support-Calka.pdf#page=50) report much finer Gumbel results for **uniform interior** samples of smooth convex bodies. The planar interior distributional result of Bräker–Hsing–Bingham is also cited in the 2025 approximation paper. Neither is asserted to be new here. The differences are almost-sure nested sampling, the older explicit boundary claim, permitting flat \(C^2\) regions and power collar densities, and (1)'s logarithmic tail exponents, which are away from the Gumbel window. For polytopal boundaries the vertex-driven geometry is different and not covered. Targeted literature and repository searches did not locate the combined flat-curvature, power-collar and log-tail conclusions above.

## Scope relative to prior results

The original everywhere-positive-curvature almost-sure leading boundary formula follows from Penrose–Yang (2025) together with the metric comparison; see also [arXiv:2508.16442](https://arxiv.org/abs/2508.16442) for the corresponding optimal-boundary-density Gumbel law. The distinct extensions here concern flat C² contacts, power collar densities, and macroscopic logarithmic tails. This is not a first closure of the earlier positive-curvature formula.
