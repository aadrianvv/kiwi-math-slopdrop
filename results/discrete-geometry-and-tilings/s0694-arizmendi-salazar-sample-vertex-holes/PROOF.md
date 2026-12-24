# The exact largest volume of a sample-vertex random convex hole

**Scope and priority.** [Peres–Yang, October 2026, Theorem 1.3 and §1.2](https://arxiv.org/html/2610.09790v2#Thmtheorem1.3) already prove almost-sure convergence to coefficient \(d\) for the largest unrestricted empty convex body in the iid uniform model in every convex body. In particular they already refuted the first planar guess in [Arizmendi–Salazar, §6](https://arxiv.org/pdf/1506.04307#page=9). The contribution here is the **sample-vertex** result, even for every prescribed fixed number \(k\ge d+1\) of vertices. Their [Theorem 1.3](https://arxiv.org/pdf/1506.04307#page=2) and §6 asked separately about polygons with vertices required to be sample points. Its planar coefficient is also 2, even for triangles. The fixed affine-template result is also recorded below, via the same sheared targets; the unrestricted bounds are included for context and as an independent proof, not a second result or a priority claim. Arizmendi–Salazar’s earlier coefficient 1 for a prescribed *homothetic* template is unaffected. This is separate from the [largest number of vertices](../../analysis-probability-and-optimization/s0180-random-largest-convex-hole/PROOF.md).

For each fixed \(d\ge2\), let \(X_1,\ldots,X_n\) be independent uniform points in a convex body \(K\subset\mathbb R^d\), \(V=|K|>0\). Denote by \(A_n\) the supremum of volumes of convex bodies inside \(K\) whose interiors contain no sample point. For fixed \(k\ge d+1\), let \(A_{n,k}\) be the largest volume of such a polytope whose vertices are exactly \(k\) sample points (zero if there is none). For a fixed full-dimensional convex body \(L\) also let \(A_n^{\rm aff}(L)\) be the supremum amongst nonsingular affine images of \(L\) that are contained in \(K\) and contain no sample point. Then
\[
 \frac{nA_n}{V\log n},\qquad \frac{nA_{n,k}}{V\log n},\qquad
 \frac{nA_n^{\rm aff}(L)}{V\log n}
 \quad\longrightarrow\quad d
 \quad\text{in probability}.                                                      \tag{1}
\]
All three limits also hold in mean. For the sample-vertex statistic the convergence is moreover **almost sure**, simultaneously for every fixed \(k\ge d+1\) along the same iid sequence (§3).
In particular even empty **simplices** have the optimal leading volume. The theorem concerns a fixed \(k\) or fixed affine template, not a simultaneous limit over growing vertex counts. The supremum for arbitrary convex holes is unchanged if boundary sites are forbidden too, by shrinking; the sample-vertex version naturally imposes interior emptiness.

## 1. The unrestricted upper bound (prior; independent proof)

Normalize \(V=1\). All functionals in (1) are invariant under volume-preserving affine normalization; John's theorem lets us take \(B(0,b_d)\subset K\subset B(0,B_d)\) with fixed dimensional constants (start with an affine image whose John ellipsoid is the unit ball, then rescale it to unit volume).

For every \(0<a\le1\) and fixed sufficiently small \(\eta>0\), there is a deterministic family of at most
\[
 C_{d,\eta}\,a^{-d}(1+\log(1/a))^d                                             \tag{2}
\]
convex bodies, such that every convex \(C\subseteq K\) of volume \(a\) contains a member of volume at least \((1-C_d\eta)a\). To see this, write the John ellipsoid of \(C\) as \(z+Q D_{\ell}B\), where \(Q\in SO(d)\), \(\ell_1\ge\cdots\ge\ell_d\), and \(D_{\ell}\) is diagonal. John-normalized \(C_0=D_{\ell}^{-1}Q^{-1}(C-z)\) lies between \(B\) and \(dB\). Thus every \(\ell_i\) is bounded above, their product is comparable to \(a\), and each is at least \(c_d a\). Round each half-axis upwards to a scale in a factor-\((1+\eta)\) progression, obtaining \(L_i\). There are \(O_{d,\eta}((1+\log(1/a))^d)\) possible vectors \(L\) with product comparable to \(a\), and preserve the weak ordering.

For a fixed \(D=\operatorname{diag}(L_i)\), let \(\mathcal U\) be the exponential image of the small skew-matrix box \(|S_{ij}|<\eta L_j/L_i\) for \(i<j\). It has Haar measure at least \(c_d\eta^{d(d-1)/2}\prod_{i<j}(L_j/L_i)\), since the Jacobian of the exponential coordinates is bounded below near zero. The matrices \(D^{-1}SD\) have operator norm \(O_d(\eta)\); therefore \(D^{-1}UD\) and its inverse are \(O_d(\eta)\)-close to the identity for \(U\in\mathcal U\). Take a maximal family of disjoint left translates \(Q_i\mathcal U\). There are at most \(C_{d,\eta}\prod_{i<j}(L_i/L_j)\) of them, and any \(Q\) satisfies \(Q_i^{-1}Q\in\mathcal U\mathcal U^{-1}\) for some \(i\), by intersection of the translates. It follows that \(D^{-1}Q_i^{-1}QD\) is \(O_d(\eta)\)-close to the identity. For that orientation the center lattice, with spacings \(\eta L_j\) in its frame and restricted to a fixed bounded enlargement of the containing ball, has at most \(C_{d,\eta}a^{-1}\) points and supplies \(z'\) with \(|D^{-1}Q_i^{-1}(z-z')|\le C_d\eta\). Since the \(L_i\) are bounded above,
\(\prod_{i<j}(L_i/L_j)\le C_d\prod_i L_i^{-(d-1)}\le C'_d a^{-(d-1)}\).

Consequently \(C'=D^{-1}Q_i^{-1}(C-z')\) differs from its John-normalized \(C_0\) in Hausdorff distance by \(O_d(\eta)\), by combining the center and rotation estimates with \(D^{-1}D_\ell=I+O_d(\eta)\). Take a finite Hausdorff \(\eta\)-net \(N\) in the compact class \(B\subset N\subset dB\). For the selected \(N\), \(d_H(N,C')\le C_d\eta\). Since \(h_N\ge1\), the support inequality gives \((1-C'_d\eta)N\subset C'\) for large enough \(C'_d\), and \(C'\subset N+C_d\eta B\subset(1+C_d\eta)N\). The inner shrunken net member hence has relative volume at least \(1-C''_d\eta\). Applying \(z'+Q_iD\) to each shrunken \(N\) completes (2). The shape net is fixed as \(a\downarrow0\); its size only affects \(C_{d,\eta}\).

If an empty convex body has volume at least \(a\), shrink it about one of its interior points to volume exactly \(a\) and select the inner net member. This net member is also inside \(K\), so when applying the union bound discard candidates not contained in \(K\) and those of volume less than \((1-C_d\eta)a\). For every remaining candidate, the probability of avoiding its interior is at most \(\exp(-(1-C_d\eta)na)\). Thus
\[
 \Pr(A_n>a)\le C_{d,\eta}\,a^{-d}(1+\log(1/a))^d e^{-(1-C_d\eta)na}.              \tag{3}
\]
If \(a=(d+\epsilon)\log n/n\), first choose \(\eta\) so \((1-C_d\eta)(d+\epsilon)>d\); the bound tends to zero by a power of \(n\) up to logarithms. Integrating (3) from this \(a\) to 1 costs \(o(\log n/n)\), since its prefactor decreases with \(a\) and the exponential integrates to at most its initial value times \(O(1/n)\). This proves the upper claims in (1) for all three statistics.

## 2. Nearly independent oblique templates: the matching coefficient

Use coordinates \((x,y)\in\mathbb R^{d-1}\times\mathbb R\) and fix a \(k\)-vertex polytope \(P_0\) with interior in a sufficiently small cube in the John inner ball. Fix \(0<c<d\), \(0<\epsilon<1\). Choose disjoint positive-volume regions \(D_i\subset P_0\) very close to its \(k\) vertices. Every selection of one point per \(D_i\) remains in convex position and has hull volume at least \((1-\epsilon)|P_0|\): each vertex has a strict exposing functional against the other vertices, and volume is continuous in the selected coordinates. Such regions can be small homothetic copies of an interior ball contracted towards each vertex. Put
\[
 W=\frac{c\log n}{n|P_0|},\qquad
 T_{b,s}(x,y)=(x,b+s\cdot x+Wy).
\]
For \(b\) and the \(d-1\) slope coordinates \(s_i\) in a fixed sufficiently small interval, all \(T_{b,s}P_0\) are inside \(K\), and have volume \(c\log n/n\). Mesh the offsets at spacing \(C_0W\) for a sufficiently large fixed \(C_0\), so equal-slope regions are disjoint, and the slopes on a rectangular product mesh with coordinate spacing \(W(\log n)^2\). There are \(N=n^{d+o(1)}\) regions. Orientations are not assumed independent; instead, each two different slopes have \(\alpha=|s-s'|_\infty\ge W(\log n)^2\). An overlap satisfies \(|b-b'+(s-s')\cdot x|\le C W\), since the untransformed vertical coordinates of both templates are bounded. At fixed other horizontal coordinates, the maximizing coordinate has available length \(O(W/\alpha)\), and the vertical length is \(O(W)\). Thus the overlap volume is \(O(W^2/\alpha)\), and its intensity at size \(n\) is \(O(1/\log n)\).

As in an ordinary Poissonization, use arrivals of intensity \(dt\) times uniform probability on \(K\), but impose two cutoffs \(n_\pm=n(1\pm n^{-1/4})\). For each tested image require one site in every \(T_{b,s}D_i\) by \(n_-\), exactly one in it by \(n_+\), and no other site in \(T_{b,s}P_0\) by \(n_+\). The single-test probability is
\[
 p=e^{-n_+|T_{b,s}P_0|}\prod_i n_-|T_{b,s}D_i|=n^{-c+o(1)},
\]
since all \(n_-|T_{b,s}D_i|\) are comparable to \(\log n\). Its success yields a \(k\)-hole of volume at least \((1-\epsilon)c\log n/n\) at every intermediate sample count.

For a pair of different-slope tests, write the joint event as a sum over the partial matchings of cells that reuse one common point. Relative to the product \(p^2\), the union void factor costs at most \(\exp(n_+|\text{overlap}|)=1+o(1)\). A reused point in cells \(B,B'\) costs their joint intensity instead of the two single-cell intensities, a ratio \(|B\cap B'|/(n_-|B||B'|)=O((\log n)^{-3})\). For disjoint-point factors, drop any restrictions from lying within the other test region; this only increases the integral. The number of partial matchings depends only on the fixed \(k\). Hence every distinct pair has joint success probability at most \((1+o(1))p^2\), uniformly; equal-slope pairs are independent. Since \(Np=n^{d-c+o(1)}\to\infty\), the second moment shows a success with probability tending to one.

With probability tending to one \(N_{n_-}\le n\le N_{n_+}\) for the Poisson counts. The first \(n\) arrivals have the fixed-size independent uniform law, and the success persists between these cutoffs, giving the asserted lower bound without incorrectly assuming sample-monotonicity of the hole statistic. Letting \(c\uparrow d\) and \(\epsilon\downarrow0\) proves the lower probability and mean bounds for \(A_{n,k}\) and \(A_n\).

For the prescribed affine template use \(L\) in place of \(P_0\), after fitting a fixed affine copy inside the small cube. Require complete emptiness by \(n_+\), without any occupied regions. Each probability is \(n^{-c+o(1)}\), overlaps affect its product with another by only the void factor just bounded, and a success persists for the first \(n\) arrivals. This proves the remaining affine-template lower bound.

## 3. Almost-sure sample-vertex convergence without monotonicity

Normalize to unit ambient volume and put all samples on one uniform space-time Poisson process of rate one. Fix \(c<d\), the vertex tolerance in §2, and small \(\delta,\gamma>0\) with \(\gamma<1\) and \(c(1+2\delta)+(d-1)\gamma<d\). At geometric bases \(n=\lfloor(1+\delta)^j\rfloor\), use the same test sets of volume \(c\log n/n\) and offset grid as in §2, but space the slopes by \(Wn^\gamma\). There are \(n^{d-(d-1)\gamma+o(1)}\) tests, and distinct-slope overlaps have intensity \(O(\log n/n^\gamma)\) at the late clock. Require the vertex cells to have their one point by intensity \((1-\delta)n\), and no further point anywhere in the test region by intensity \((1+2\delta)n\). Each test has probability \(n^{-c(1+2\delta)+o(1)}\).

The proof of §2 now gives joint success probabilities at most the products times \(1+O(\log n/n^\gamma)\): use its union-void factor and the partial-matching sum, where each reuse contributes at most \(O(1/(n^\gamma\log n))\) relative to two single-cell intensities. Same-slope tests are independent. If \(Y\) is the number of successes, then \((\mathbb E Y)^{-1}\) decays polynomially by the choice of \(\delta,\gamma\), and
\[
 \Pr(Y=0)\le (\mathbb E Y)^{-1}+O(\log n/n^\gamma)
\]
is summable on these geometric bases. The Poisson early count is at most \(n\) and the late count at least the next geometric base except with exponentially small probability. No independence across bases is needed. By Borel–Cantelli a successful polygon of volume at least \((1-\epsilon)c\log n/n\) persists throughout each eventual block: all required sites are already present and none of the added sites up to the end of the block obstructs the hull. Since \(N/\log N\) is increasing there, the normalized liminf is at least \((1-\epsilon)c\). Taking countable choices \(c\uparrow d\), \(\epsilon\downarrow0\), and all fixed vertex counts proves the simultaneous liminf. Peres–Yang's unrestricted almost-sure upper bound supplies the limsup.
