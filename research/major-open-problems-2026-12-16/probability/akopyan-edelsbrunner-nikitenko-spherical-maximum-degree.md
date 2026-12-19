# The two-integer maximum-degree law for a uniformly inscribed random polytope

Research proof, 19 December 2026. A companion to the relative single-vertex comparison for question 7 of [Akopyan, Edelsbrunner and Nikitenko, The Beauty of Random Polytopes Inscribed in the 2-Sphere (2020 preprint), §9](https://arxiv.org/pdf/2007.07783#page=17), [published question 7, p. 340](https://pub.ista.ac.at/~edels/Papers/2025-14-RandomPolytopes.pdf#page=15). The question explicitly asks whether planar Delaunay degree results transfer to spherical inscribed polytopes. Here the statistic is the **maximum simultaneously over all vertices**. We transfer the sharp concentration intervals of [Bonnet and Chenavier, The maximal degree in a Poisson–Delaunay graph, Bernoulli 26 (2020), 948–979](https://arxiv.org/pdf/1804.01416) from their homogeneous Poisson Euclidean model, without assuming independent degrees.

**Theorem.** Fix \(d\ge2\), and let \(\Delta_n\) denote the maximum vertex degree of the convex hull of \(n\) independent uniform points on \(S^d\subset\mathbb R^{d+1}\). Let \(D\) denote the degree at an inserted origin of a unit-intensity Poisson Delaunay graph in \(\mathbb R^d\). Log-linearly interpolate \(G(j)=\mathbb P(D>j)\) to a strictly decreasing continuous \(G_c\) at large arguments, and set
\[
 I_n=\left\lfloor G_c^{-1}(1/n)+\tfrac12\right\rfloor .
\]
Then \(\mathbb P(\Delta_n\in\{I_n,I_n+1\})\to1\) if \(d=2\). For \(d\ge3\), put \(l_d=\lfloor(d+3)/2\rfloor\). Then
\[
 \mathbb P(I_n+1-l_d\le\Delta_n\le I_n+1)\longrightarrow1 .
\]
In each dimension \(I_n\sim \tfrac{d-1}{2}\log n/\log\log n\), and \(\mathbb E\Delta_n\sim I_n\). In \(d=2\) there is a strictly increasing sequence of deterministic integer sample sizes \(n_j\) such that \(\mathbb P(\Delta_{n_j}=j)\to1\). There is no two-integer claim for \(d\ge3\).

## 1. Spherical upper bound

Write \(H(k)=\mathbb P(D\ge k)=G(k-1)\) and let \(D_n\) be the degree of the first of the \(n\) spherical sites. By [the companion relative degree comparison](akopyan-edelsbrunner-nikitenko-spherical-degree-relative-poisson.md),
\(\mathbb P(D_n=j)/\mathbb P(D=j)=1+o(1)\) uniformly over all \(d+1\le j\le A\log n\), for each fixed \(A\). Uniformity follows directly from the sequential statement for every \(j=o(n^{2/(d+2)})\).

For every prescribed \(B<\infty\), one can fix \(A\) large enough that \(\mathbb P(\Delta_n>A\log n)=O(n^{-B})\). Indeed, at angular scale \(h=C(\log n/n)^{1/d}\), take a deterministic \(h/4\)-net with \(O(h^{-d})\) points. Balls of radius \(h/4\) about net points each have mass at least \(c_d h^d\); by a union bound all are occupied with failure \(O(n^{-B})\) for large \(C=C(d,B)\). Every sphere direction is therefore within \(h\) of a sample point. A supporting unit normal of any hull edge makes its two endpoints nearest spherical sites, so both are within \(h\) of that normal and within \(2h\) of each other. Every \(2h\)-cap about any sample point is contained in a \(3h\)-cap about a net point. The expected count of the latter is \(O_{d,C}(\log n)\); a binomial Chernoff bound and union bound give the asserted simultaneous degree bound.

In particular, for \(k\le A\log n\), vertex exchangeability and the relative comparison imply
\[
 \mathbb P(\Delta_n\ge k)\le (1+o(1))n H(k)+O(n^{-B}).
 \tag{1}
\]
Bonnet–Chenavier [Lemma 8(i)](https://arxiv.org/pdf/1804.01416#page=7) gives \(nH(I_n+2)\to0\). Their Lemma 7 gives the stated leading order of \(I_n\).

## 2. Euclidean block witnesses

Let \(Q\subset\mathbb R^d\) be a centered cube of side \(L=\lfloor(\log n)^{1/d}\rfloor\), and let \(H_Q\) be its closed \(\ell^\infty\)-neighborhood of radius \(3R\), where \(R=C(\log n)^{1/d}\). Here \(C\) may depend on \(d\) and a prescribed large error exponent \(B\). For a configuration restricted to \(H_Q\), define its **certificate** to be the existence of a site \(x\in Q\) whose Euclidean Voronoi cell in that restriction lies in \(B(x,R)\) and has at least \(k\) facets.

With probability \(1-O(n^{-B})\) in a unit Poisson process, every \(x\) in its core \(Q\) has such a bounded restricted cell (independently of its number of facets) and these cells agree with the whole-space cells. For each Palm \(x\in Q\), fix a finite angular cover by cones, with the half-angle of each at most \(\pi/12\) and such that every direction lies in one of the cones. Require one other point in each cone within distance \(R/2\) of \(x\). Each such sector is entirely in \(H_Q\), and each has volume at least \(c_dR^d\). For any direction \(u\), one of the points \(y\) then has angle at most \(\pi/6\) to \(u\) as seen from \(x\), and its Voronoi bisector bounds the ray in that direction at distance \(|y-x|/(2\cos\angle(y-x,u))<R\). The expected number of failing core sites is \(O(|Q|e^{-c_dR^d})\) by Mecke. Sites outside \(H_Q\) are at distance at least \(3R\) from \(x\in Q\), and cannot affect a cell inside \(B(x,R)\).

Let \(p_n(k)\) be the certificate probability under unit Poisson sampling on \(H_Q\). We use the following lower estimates:
\[
 \begin{array}{ll}
 d=2: & p_n(k)\ge c |Q|H(k)-O(n^{-B}),\quad k\sim \tfrac12\log n/\log\log n,\\
 d\ge3: & p_n(k)\ge c H(k)-O(n^{-B}) .
 \end{array}
 \tag{2}
\]
For \(d=2\), tile \(Q\) by \(|Q|\) unit squares. In each, the whole-space probability of some degree at least \(k\) is at least \(H(k)/5\) for large \(k\), by Bonnet–Chenavier [Proposition 11](https://arxiv.org/pdf/1804.01416#page=9). Their [Proposition 10](https://arxiv.org/pdf/1804.01416#page=8) for the core \(Q\) bounds the probability of at least five such sites by
\[
 (c_4 |Q| k^{-2}+c_5^k|Q|^2 k^{-2k/23})\,\mathbb P(D=k)=o(H(k)).
\]
Outside that exceptional event the number of successful unit squares is at most four. The expectation of their count restricted to this complement is at least \(|Q|(H(k)/5-o(H(k)))\). Divide by four to lower-bound the probability of some success, then discard the preceding stabilization failure. This is the Euclidean planar block argument of their §4.1.

For \(d\ge3\), let \(N_k\) be the number of degree-at-least-\(k\) core sites in the whole-space diagram and \(Z\) the total number of core sites. Then \(\mathbb EN_k=|Q|H(k)\) by Mecke. For \(h=\lceil C'\log n\rceil\) with \(C'\) sufficiently large, \(\mathbb E[Z\mathbf1_{\{Z>h\}}]=|Q|\mathbb P(\operatorname{Poi}(|Q|)\ge h)=O(n^{-B})\), increasing \(C'\) if needed. Since \(N_k\le Z\), \(h\mathbb P(N_k\ge1)\ge |Q|H(k)-O(n^{-B})\). Again discard stabilization failure. This is the coarse Euclidean block estimate, also obtainable from their Proposition 12.

## 3. Fixed-count spherical transference

At any pole \(p\in S^d\), use stereographic coordinates \(w=2x_\perp/(1+x\cdot p)\), measured in an orthonormal frame of \(p^\perp\). Set \(y=(n/\omega_d)^{1/d}w\), where \(\omega_d=\mathcal H^d(S^d)\). Spherical sampling in this chart has density
\[
 n^{-1}g_n(y),\qquad g_n(y)=\left(1+\tfrac14(\omega_d/n)^{2/d}|y|^2\right)^{-d}.
\]
Inside \(H_Q\), \(g_n=1+O((\log n/n)^{2/d})\) uniformly. Pack \(m_n\asymp n/\log n\) disjoint inverse-chart copies of \(H_Q\) on the sphere: each fits in an angular ball of radius \(C_d(\log n/n)^{1/d}\), and a maximal family of centers separated by twice this radius furnishes the required number by the cap-volume packing and covering bounds.

A local certificate in such a chart implies the spherical hull has a vertex of degree at least \(k\). In fact each facet of the bounded restricted planar Voronoi cell represents a Delaunay neighbor of \(x\), included in some incident Delaunay \(d\)-simplex. The circumcenter is in the cell, so each such simplex has its empty circumball inside \(B(x,2R)\subset H_Q\). A bounded Euclidean ball is the stereographic image of a spherical cap avoiding the omitted pole, and its affine boundary plane supports the full convex hull whenever the cap interior is empty. The potentially missing sites outside the chart copy cannot lie in that cap. General position holds almost surely since the original samples have a density; in particular each corresponding supporting simplex contributes its edges to the hull. Thus the neighborhood certificate uses only the chart and does not rely on the other spherical sites.

For either one or two of the disjoint copies, let \(V\) be the sum of their Euclidean chart volumes and \(a=(1/n)\sum\int_{H_Q}g_n(y)\,dy\) their total spherical sampling probability. With respect to one or two independent unit Poisson processes on the chart copy or copies, the fixed-\(n\) restriction has likelihood at total count \(b\)
\[
 \frac{(n)_b}{n^b}\,e^V (1-a)^{n-b}\prod_{i=1}^{b}g_n(y_i),
 \tag{3}
\]
where \((n)_b=n(n-1)\cdots(n-b+1)\) and the empty product equals one. This follows by the binomial and Poisson Janossy densities on the disjoint union. At \(b\le C''\log n\), the logarithm in (3) is uniformly \(O((\log n)^2/n+\log n\,(\log n/n)^{2/d})=o(1)\). Both reference and actual probabilities of higher counts are \(O(n^{-B})\) for any prescribed fixed \(B\) by choosing \(C''\) large enough. In particular, if \(np_n(k)/\log n\to\infty\), the one-copy probability is \((1+o(1))p_n(k)\) and the two-copy joint probability is \((1+o(1))p_n(k)^2\), uniformly over all distinct copies. The additive \(O(n^{-B})\) errors are negligible relative to \(p_n(k)^2\) for \(B>3\).

The number of certified spherical copies thus has expectation \((1+o(1))m_n p_n(k)\to\infty\) and variance divided by squared expectation tending to zero. Consequently \(\mathbb P(\Delta_n\ge k)\to1\). In the plane take \(k=I_n\): Bonnet–Chenavier Lemma 8(ii), \(l=0\), gives \(n H(I_n)\to\infty\), as needed by (2). In \(d\ge3\) take \(k=I_n+1-l_d\). The same lemma with \(l=l_d-1\) gives \(n H(k)/\log n\to\infty\), because \(2(l_d-1)/(d-1)>1\). This finishes the concentration claims.

## 4. Mean and the planar single-integer subsequence

The lower bounds give \(\mathbb E\Delta_n\ge(1-o(1))I_n\). By [Bonnet–Chenavier Proposition 6](https://arxiv.org/pdf/1804.01416#page=6), \(H(k+1)/H(k)\to0\). Sum (1) for \(k\ge I_n+2\) up to \(A\log n\); the tail sum is at most \((2+o(1))nH(I_n+2)+o(1)=o(1)\) and the remaining contribution is \(O(n^{1-B})\). This gives \(\mathbb E\Delta_n\le I_n+1+o(1)\).

In \(d=2\) define \(\rho_j\) by \(G_c(j-1/2)=1/\rho_j\), and let \(n_j=\lceil\rho_j\rceil\). The sequence is strictly increasing eventually since \(G(j)/G(j-1)\to0\). Log-linear interpolation gives \(\rho_jH(j)=\sqrt{G(j-1)/G(j)}\to\infty\) and \(\rho_jH(j+1)=\sqrt{G(j)/G(j-1)}\to0\). Also \(j\sim \tfrac12\log n_j/\log\log n_j\) by Lemma 7. Apply (2)–(3) with \(k=j\) at sample size \(n_j\) for the lower bound and (1) with \(k=j+1\) for the upper bound. This is the spherical fixed-count counterpart of Bonnet–Chenavier Corollary 2.

**Scope and priority.** The concentration intervals, typical-tail estimates and planar multi-exceedance bound are Bonnet–Chenavier's in the Euclidean homogeneous Poisson setting. The new conclusion is their transfer with the same integer centering to a compact sphere with exactly \(n\) uniform sites. Bonnet–Gordon [arXiv:2503.24024](https://arxiv.org/abs/2503.24024) study spatial beta and beta-prime Delaunay graphs, not the fixed-count uniform sphere. Broutin–Devillers–Hemsley [2014, §8.4](https://perso.lpsm.paris/~broutinn/pub/BrDeHe2014a.pdf#page=43) give a polylogarithmic bound for a planar smooth convex sampling domain, which is not an inscribed random sphere or an integer concentration law. A targeted search did not locate the spherical transfer. This does not give the global count law for the number of degree-\(k\) vertices or a two-integer result above \(d=2\).
