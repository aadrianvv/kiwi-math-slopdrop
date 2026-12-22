# Sharp high-dimensional volume profiles of random hulls in all fixed \(1<p<\infty\) balls

**Sources and scope.** [Pivovarov (2007), Theorem 2.4 and §2.3](https://www.impan.pl/shop/publication/transaction/download/product/90763#page=4) gives the coarse \((d/2)\log d\) logarithmic threshold for spherical samples in the Euclidean ball, and explicitly suggests the uniform-convex-body problem. [Bonnet–Chasapis–Grote–Temesvari–Turchi (2019), Theorem 1.1, Corollary 1.2 and Remark 3.6](https://arxiv.org/abs/1802.04089) treat rotational beta-polytopes (including uniform Euclidean samples) and constrain the transition scale, with 0/1 when the centered logarithmic sample size divided by \(d\) tends to the corresponding signed infinity for fixed beta. At \(p=2\) the exact finite profile also follows directly from their standard cap integrals, as checked below. [Minas Pafis (August 2026), Theorems 1.6–1.7](https://arxiv.org/pdf/2608.29972#page=5) already prove **existence of a sharp threshold for each fixed \(p>1\)**, using the lower bound \(C_p d\log d-c_p' d\) for the mean negative log depth and a general upper bound of that order. His Theorem 1.1 is a general log-depth/Cramér comparison. For nonrotational \(p\ne2\) the new assertions here are the exact \(\tfrac12\) coefficient, the \(c_p d\) centering and the full \(d\)-scale captured-mass profile (with the stated radial-sampling and fixed-beta testing variants); neither existence nor order \(d\log d\) is claimed as new. A targeted search found no exact prior for these sharper nonrotational formulas. This belongs to the same high-dimensional volume-threshold project as the separate simplex and cross-polytope results, not a claim that the exponential \(p=1\) mechanism extends to \(p>1\).

Write \(B_p^d=\{x:\sum_i|x_i|^p\le1\}\) and \(\mu_{p,d}\) for its uniform law. Let \(P_N\) be the hull of \(N\) independent \(\mu_{p,d}\)-samples. Define, with \(\psi=(\log\Gamma)'\),
\[
 c_p=\log(2\Gamma(1+1/p))+\frac1p-\frac12\log(4\pi e)
               +\frac12\log[p(p-1)]+\frac{p-2}{2p}\psi(1/p).
\tag{1}
\]
**Theorem.** For every fixed \(1<p<\infty\), if
\[
            \log N=(d/2)\log d+c_p d+s d+o(d),
\]
then
\[
                 \mu_{p,d}(P_N)\ \longrightarrow\ \exp(-e^{-2s})
\tag{2}
\]
in probability and every finite \(L^q\), for each real \(s\). The endpoint limits 0 and 1 hold when the centered logarithmic size divided by \(d\) tends to \(-\infty\) and \(+\infty\). More generally the same sample scale holds if the sampling law has independent cone direction and a radius \(R_d\in[0,1]\) with \(P(R_d\ge1-d^{-2})\ge e^{-o(d)}\), covering cone-boundary samples and every fixed beta density proportional to \((1-\|x\|_p^p)^{\beta-1}\), \(\beta>0\). The measured mass may be any fixed such beta law with parameter \(\alpha>0\) (uniform is \(\alpha=1\)); the resulting profile is \(P(Q_\alpha\ge e^{-2s})\) with \(Q_\alpha\sim\mathrm{Gamma}(\alpha,1)\).

## 1. Deterministic near-boundary volume estimates

For a uniform or fixed-beta test point, absorb all coordinate signs by symmetry. Its Gamma representation is \(x=y/T^{1/p}\) in the unit ball with
\[
 y_i=E_i^{1/p},\quad E_i\ \text{iid }\mathrm{Gamma}(1/p,1),\quad
 Q\sim\mathrm{Gamma}(\alpha,1)\ \text{independent},\quad T=\sum_i E_i+Q.
\]
This follows from the same Gamma–Dirichlet change of variables as the [Barthe–Guédon–Mendelson–Naor representation](https://arxiv.org/abs/math/0503650). Work in the translated unscaled body \(K_T-y\), where \(K_T=\{z:F(z)\le T\}\), \(F(z)=\sum |z_i|^p\), and the available slack is \(Q=T-F(y)\). Set
\[
   \ell(w)=p\sum_i y_i^{p-1}w_i,\quad
   D_i=p(p-1)y_i^{p-2},\quad
   B_y(w)=F(y+w)-F(y)-\ell(w)\ge0 .
\]
We show that the smallest half-body volume at \(y\) has log
\[
      \log\!\left(|B_2^d|(2Q)^{d/2}\prod_i D_i^{-1/2}\right)
              +o_{\mathbb P}(d).
\tag{3}
\]
The bound and its proof also apply if the level \(T\) is changed by \(o(1)\), or if all \(y_i\) are multiplied by \(1+O(d^{-2})\) with \(T=O(d)\). In those cases the new slack differs by \(o(1)\), and the Hessian log determinant changes by \(o(d)\). We detail below which typical-point estimates are used; in particular each error is uniform on compact positive slack ranges. Since such ranges cover all but arbitrarily small test probability, we may impose \(Q\in[q_-,q_+]\) with fixed \(0<q_-<q_+<\infty\) until the last step. Also \(T=O(d)\) with probability tending to one.

Let \(G=\{i:y_i\ge d^{-1/(8p)}\}\) be the good coordinates, \(m=|G|\), \(k=d-m\). The \(p\)-th root of \(\mathrm{Gamma}(1/p,1)\) has bounded density near zero and an integrable absolute logarithm. Thus
\[
       k\log d=o_{\mathbb P}(d),\qquad
       \sum_{i\notin G}|\log y_i|=o_{\mathbb P}(d),
\tag{4}
\]
by expectation and Markov. All subsequent estimates depend on these errors, the compact slack bounds and \(T=O(d)\).

**Upper bound.** The outward gradient half-space \(\ell(w)\ge0\) intersects \(K_T-y\) only where \(B_y(w)\le Q\). Exponential integration with \(u=d/(2Q)\) bounds its volume by
\[
 e^{uQ}\prod_{i=1}^{d} Z_i(u),\qquad
 Z_i(u)=y_i\int_\mathbb R e^{-u y_i^p (|1+z|^p-1-pz)}\,dz .
\]
The scalar function \(\omega(z)=|1+z|^p-1-pz\) has a unique minimum at zero, \(\omega(z)\sim p(p-1)z^2/2\) there, and grows like \(|z|^p\) at infinity. Scalar Laplace integration gives on good coordinates \(Z_i(u)=\sqrt{2\pi/(u D_i)}(1+o(1))\) uniformly because \(u y_i^p\ge c d^{7/8}\). This follows by scaling the quadratic neighborhood and bounding the rest by exponential tails. On all coordinates \(\int e^{-A\omega(z)}dz\le C_p(1+A^{-1/p})\) by splitting a fixed compact interval and its power-growth tail. In particular on bad coordinates \(Z_i\le C_p(y_i+u^{-1/p})\le C_p'\); the upward error in its logarithm compared to the Gaussian-factor logarithm is at most \(C_p(1+\log d+|\log y_i|)\). By (4) the total upper error is \(o_{\mathbb P}(d)\). Thus the log cap volume is at most \((d/2)\log(4\pi e Q/d)-\tfrac12\sum_i\log D_i+o_{\mathbb P}(d)\), the right side of (3) by Stirling.

**Lower bound for all directions.** Let \(\epsilon=d^{-1/16}\). In good coordinates take the ellipsoid
\[
  \sum_{i\in G}D_i w_i^2\le2Q(1-\beta_p\epsilon),
\]
with a sufficiently large constant \(\beta_p\) depending only on \(p\). Intersect it with the single symmetric slab \(|p\sum_{i\in G} y_i^{p-1}w_i|\le \epsilon Q\), and with the coordinate conditions \(|w_i|\le\epsilon y_i\) for \(i\in G\). In each bad coordinate take the independent symmetric interval \(|w_i|\le d^{-4}\). Denote the resulting centered symmetric body by \(S\). On a good coordinate the quadratic Taylor bound is uniform for \(|w_i|\le\epsilon y_i\), with relative bound \(1+C_p\epsilon\) for the corresponding summand of \(B_y\), including for \(1<p<2\), because the segment stays a positive relative distance from zero. The choice of \(\beta_p\) leaves at least \(3\epsilon Q\) slack in this quadratic part, and the good linear part costs at most \(\epsilon Q\). On the bad coordinates \(y_i\le1\); the changes of \(|y_i+w_i|^p\) sum to \(O_p(d^{-3})=o(\epsilon Q)\) by the derivative bound on \([-2,2]\). Thus \(y+S\subset K_T\).

The volume loss from the slab and truncation in the good ellipsoid is only polynomial. In Euclidean coordinates \(z_i=\sqrt{D_i}w_i\), the slab functional has squared norm
\[
       \sum_{i\in G}\frac{p^2 y_i^{2p-2}}{D_i}
             =\frac{p}{p-1}\sum_{i\in G}y_i^p=O_p(d).
\]
Its slab therefore retains a fraction at least \(c_p'\epsilon\) of the ball volume, using the explicit first-coordinate density of the uniform \(m\)-ball (at least a constant times \(\sqrt m\) in a fixed multiple of \(m^{-1/2}\) near zero, since the radius is in a fixed compact positive range). In these coordinates the coordinate restrictions have thresholds \(\epsilon y_i\sqrt{D_i}=\epsilon\sqrt{p(p-1)}\,y_i^{p/2}\ge c_p' d^{-1/8}\). Their excluded union has relative volume at most \(C_p d e^{-c_p' d^{3/4}}=o(\epsilon)\) by the corresponding ball marginal tail. This bound is unconditional within the ball, so subtract it from the slab fraction without assuming independence. Hence
\[
  |S|\ge (2d^{-4})^k\,c_p'\epsilon\,
            |B_2^m|\,[2Q(1-\beta_p\epsilon)]^{m/2}
                      \prod_{i\in G}D_i^{-1/2}.
\]
By (4), its logarithm differs below from the right side of (3) by at most \(O_p(d\epsilon+k\log d+\log d+\sum_{i\notin G}|\log y_i|)=o_{\mathbb P}(d)\). The dimension switch in \(|B_2^m|\) costs \(O(k\log d)\) by Stirling. Any half-space through \(y\) captures half of \(y+S\), because \(S=-S\); taking half-spaces whose boundary contains \(y\) suffices for depth. This proves the matching lower bound in (3). Small radius or center changes as specified preserve (4) (or one can keep the original set of good indices and change their deterministic lower threshold by a harmless fixed factor), all Taylor/volume bounds, and the asymptotic in (3).

## 2. Exact logarithmic depth window

Let \(q_d(x)\) be the Tukey half-space depth of the sampling law at the test point \(x\). For uniform samples, divide (3) by the full volume 
\[
 |K_T|= T^{d/p}\frac{(2\Gamma(1+1/p))^d}{\Gamma(1+d/p)}.
\]
Since \(T/(d/p)\to1\), its log divided by \(d\) tends to \(\log(2\Gamma(1+1/p))+1/p\). By the law of large numbers,
\[
   \frac1d\sum_i\log D_i
      \longrightarrow \log[p(p-1)]+\frac{p-2}{p}\psi(1/p).
\]
Combining these identities and Stirling's formula for \(|B_2^d|\) gives
\[
 \frac{-\log q_d(X)-(d/2)\log d-c_p d}{d}
                 =-\tfrac12\log Q+o_{\mathbb P}(1).
\tag{5}
\]
This proves (5) for any fixed beta test law, even before changing the sampling law; \(Q\) is exactly its independent Gamma radial slack.

For the stated wider sample class the same estimate holds. Set \(r_0=1-d^{-2}\) in the unit coordinates. For a half-space \(H=\{z:v\cdot z\ge v\cdot x\}\) with positive threshold, its angular cap probability at radius \(r\) is increasing in \(r\). Thus the sampling mass of \(H\) is at least \(P(R_d\ge r_0)\) times its angular cap probability at radius \(r_0\), which is at least the **uniform-volume** fraction of \(H\) in \(r_0 B_p^d\), by radial monotonicity. Here the unscaled body level changes from \(T\) to \(r_0^p T=T+o(1)\), so (3) supplies the same logarithmic lower bound uniformly in the direction; the sample radial probability costs \(o(d)\). If the threshold is nonpositive, symmetry gives mass at least \(1/2\) instead. For the upper bound apply outward gradient \(v\) and use the angular cap probability at radius one. Every direction in this cap lies in the enlarged half-space \(\{z:v\cdot z\ge v\cdot(r_0 x)\}\) at every radius at least \(r_0\). A uniform point has radial probability \(1-r_0^d\asymp d^{-1}\) in that range, so the cone cap probability is at most \(O(d)\) times the uniform-volume fraction of the widened cap. That cap is still the outward gradient cap at \(r_0 x\) by homogeneity, and \(r_0 y\) has new slack \(Q+o(1)\) in \(K_T\). The upper bound from (3) gives exactly the same logarithmic answer. Cone-boundary sampling has radial probability one; a fixed beta radial law has \(R_d^p\sim\operatorname{Beta}(d/p,\beta)\) and mass at least polynomial in \(d^{-1}\) above \(r_0^p\), by its density near the endpoint and the fixed-shift Gamma ratios. This proves the full (5).

For comparison at \(p=2\), \(c_2=-\tfrac12\log 2\). At radius \(r\) and for rotationally symmetric draws the minimum cap is the radial one, by monotonicity in the projected center. Its mass for spherical or fixed-beta draws is a polynomial normalization times \(\int_r^1(1-z^2)^{d/2+O(1)}\,dz\). With \(1-r^2=2Q/d+o_{\mathbb P}(1/d)\), the substitution \(u=1-z^2\) gives log depth \((d/2)\log(2Q/d)+o_{\mathbb P}(d)\) as in (5). This explains the exact consistency with the classical spherical/beta cap method rather than asserting novelty of its rotational ingredient.

## 3. The actual hull, not just its expected mass

Use a depth margin \(\sqrt d\) around \(\log N\). For points with \(-\log q_d(x)\ge\log N+\sqrt d\), the membership probability is at most \(N q_d(x)\le e^{-\sqrt d}\). On the deep side \(-\log q_d(x)\le\log N-\sqrt d\), all points are contained with probability tending to one by the standard random half-space \(\varepsilon\)-net bound with \(N\varepsilon=e^{\sqrt d}\). For completeness its failure probability is at most \(2(2N+1)^{d+1}\exp(-N\varepsilon/4)\) up to an absolute change of the exponent constant: a ghost sample has at least \(N\varepsilon/2\) hits in any missed half-space with conditional probability at least \(1/2\), then condition on the combined \(2N\) observations and use at most \((2N+1)^{d+1}\) half-space traces and random exchange of the two samples. A half-space excluding all samples can be slightly widened if it separates a point from their closed hull; the usual rational-class approximation is valid on the compact support. Thus hitting all the indicated half-spaces implies inclusion of the entire deep set; this proof does not need the sample law to have a density in the ambient space.

Here \(\log N=O(d\log d)\), so the failure bound tends to zero. Fubini bounds the expected captured mass on the shallow side by \(e^{-\sqrt d}\). By (5) the intermediate depth layer has test mass \(o(1)\), because its normalized width is \(2/\sqrt d\) and the limiting law is continuous. It follows that the hull's test mass differs in probability (indeed in \(L^1\)) from the deterministic depth sublevel fraction, whose limit is \(P(-\tfrac12\log Q\le s)=P(Q\ge e^{-2s})\). This gives (2) and the general profile. The fraction lies in \([0,1]\), so convergence holds for all finite \(L^q\); monotone coupling in the sample count gives the two infinite-\(s\) limits.
