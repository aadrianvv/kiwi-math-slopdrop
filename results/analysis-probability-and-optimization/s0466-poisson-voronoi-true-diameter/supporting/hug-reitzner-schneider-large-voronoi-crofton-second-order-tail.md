# The positive second-order logarithmic tail of large Poisson–Voronoi and Crofton cells

Research proof, 19 December 2026.

[Hug–Reitzner–Schneider, Adv. Appl. Probab. 36 (2004)](https://home.mathematik.uni-freiburg.de/rschnei/LargePoissonVoronoi.pdf) pioneered the leading logarithmic tails and conditional shape theory for large Voronoi and Crofton cells. [Calka, *Asymptotic methods for random tessellations*, Remark 1.7, PDF p.14](https://lmrs.univ-rouen.fr/sites/lmrs.univ-rouen.fr/files/styles/springerlnm.pdf#page=14) recalls the leading volume rate \(-2^d\) at unit Poisson intensity. We prove that the *next-order logarithmic correction* is positive and has sharp power \((d-1)/(d+1)\) in unit-rate coordinates, for all intrinsic volumes. The coefficient is not identified. The planar conditioned outside-area scales in [Calka–Schreiber (2005), Theorems 2 and 4](https://arxiv.org/abs/math/0507463) already provide related lower-bound ingredients. Conditioning on a deterministic large inball, or finding the largest inradius, is a different problem from the matching unconditional tails below.

## 1. Unified theorem

Fix \(d\ge2,\ \alpha\ge1,\ \gamma>0\), and let \(K\) be the intersection of the origin-containing halfspaces \(x\cdot u\le p\) of a Poisson process on \(S^{d-1}\times(0,\infty)\) with intensity
\(\gamma p^{\alpha-1}dp\,\sigma_0(du)\), where \(\sigma_0\) is spherical probability measure. Let \(B\) denote the unit ball, \(V_j\) the \(j\)-th intrinsic volume, \(R_j(K)=(V_j(K)/V_j(B))^{1/j}\) and \(q=(d-1)/(d+1)\). There are \(0<c<C<\infty\), depending only on \(d,\alpha\), such that for each \(1\le j\le d\) and all sufficiently large \(x\),
\[
 -x+c x^q\ \le\
 \log \mathbb P\!\left(\frac{\gamma}{\alpha} R_j(K)^\alpha\ge x\right)
 \ \le\ -x+C x^q. \tag{1}
\]
The same argument covers any measurable radius functional lying pointwise between \(R_d\) and \(R_1\). In particular:

* A Palm typical Poisson–Voronoi cell of nuclei intensity \(\lambda\), based at its nucleus, is obtained with \(\alpha=d,\ \gamma=\lambda d\kappa_d 2^d\); the normalized volume in (1) is then \(2^d\lambda |K|\).
* The isotropic hyperplane zero cell corresponds to \(\alpha=1\), where \(\gamma R\) is the mean number of hyperplanes hitting \(RB\). The typical cell of the same stationary hyperplane mosaic has the same two-sided order in (1), including for mean width. For the size functionals covered by [Otto (2023), Theorem 2](https://arxiv.org/pdf/2106.14823#page=5), this supplements his Poisson limit in exact-CDF coordinates and his first-order quantile estimate (6.7)–(6.8), PDF p.20: the raw normalized \(1/n\)-tail quantile is \(\log n+\Theta((\log n)^q)\).
* For Voronoi nuclei in a cube of volume \(n\), the maximum normalized \(j\)-th intrinsic volume radius \(\max 2^d\lambda\kappa_d R_j(K)^d\), over the associated whole-space cells, lies between \(\log n+c_1(\log n)^q\) and \(\log n+C_1(\log n)^q\) with probability tending to one. This does not assert an extremal limit law.

## 2. Upper bound: sharp convex-body entropy and the void functional

For a fixed compact convex \(L\) containing \(0\), its containment in \(K\) is exactly the absence of all cuts with \(p<h_L(u)\), of mean
\[
  \frac{\gamma}{\alpha}\int h_L(u)^\alpha\,\sigma_0(du). \tag{2}
\]
The Alexandrov–Fenchel inequalities for the mixed volumes with the unit ball give
\(R_d(L)\le R_j(L)\le R_1(L)=\int h_L\,d\sigma_0\). Jensen at \(\alpha\ge1\) therefore gives \(\int h_L^\alpha d\sigma_0\ge R_j(L)^\alpha\). For the Voronoi identification, the map \(z\mapsto(z/|z|,|z|/2)\) takes the Poisson nuclei other than \(0\) to the stated radial process; its constraints are the perpendicular bisectors with \(0\).

Put \(R=(\alpha x/\gamma)^{1/\alpha}\). First we can restrict to \(K\subset MRB\) except for a probability \(O(e^{-2x})\), for \(M\) sufficiently large depending only on \(d,\alpha\). Indeed, if \(MRu\in K\) for any unit \(u\), choose \(u'\) from a fixed \(1/4\)-net of the unit sphere. Then the deterministic range of cuts
\(p<MR(u'\cdot v-1/4)_+\), \(v\in S^{d-1}\), must be void. Its Poisson mean is \(M^\alpha x\int(u'\cdot v-1/4)_+^\alpha d\sigma_0(v)\), a positive constant times \(M^\alpha x\), and the net cardinal is fixed. Any larger radial point forces one at radius \(MR\) by convexity. This also proves a.s. boundedness of \(K\) by letting \(R\to\infty\).

By the sharp Hausdorff entropy bound in [Bronshtein (1976), §2](https://www.mathnet.ru/php/archive.phtml?jrnid=smj&option_lang=eng&paperid=4021&wshow=paper), the compact convex sets in \(MRB\) containing the origin have an \(\epsilon R\)-net with at most \(\exp(C_0\epsilon^{-(d-1)/2})\) points. One may take representatives from the class itself, at a constant factor in the net radius. If \(K\) is within that distance of a net body \(L\), the region of cuts \(p<(h_L(u)-\epsilon R)_+\) is void. Also \((h_L-\epsilon R)_+\ge h_K-2\epsilon R\), and all support values concerned are bounded by \(MR\). For any body \(K\) being covered that satisfies \(R_j(K)\ge R\), the Lipschitz bound for the \(\alpha\)-th power on this interval, together with (2) and the mixed-volume inequality, gives mean at least \(x-C_2x\epsilon\) for this deterministic region. Union bound over the net bodies whose cells contain such a \(K\) and add the radius-trim error. Taking \(\epsilon=x^{-2/(d+1)}\) gives the upper inequality in (1).

## 3. Lower bound: positive volume from the thin outside layer

Choose \(x_0=x-\beta x^q\), with a small fixed \(\beta>0\) to be determined, and \(R_0=(\alpha x_0/\gamma)^{1/\alpha}\). The absence of all cuts with \(p<R_0\) has probability exactly \(e^{-x_0}\) and ensures \(R_0B\subseteq K\). Conditional on this event the outside cuts remain Poisson. Set \(s=x_0^{-2/(d+1)}\), \(R_1=R_0(1+s)\). For a specified \(u\in S^{d-1}\), the mean number of outside cuts excluding \(R_1u\) is
\[
 \frac{\gamma}{\alpha}\int
       \left[ \left(R_1(u\cdot v)_+\right)^\alpha-R_0^\alpha\right]_+
       \sigma_0(dv)
       \le C_3 x_0 s^{(d+1)/2}=C_3. \tag{3}
\]
Indeed the contributing spherical cap has \(u\cdot v>1/(1+s)\), of measure \(O(s^{(d-1)/2})\), and the relative power excess is at most \(O(s)\). Thus every specified direction succeeds with conditional probability at least \(a=e^{-C_3}>0\). The random spherical measure of successful directions is in \([0,1]\) and has mean at least \(a\); it is at least \(a/2\) with conditional probability at least \(a/2\), without assuming independent directions. On this event radial integration gives
\[
 |K| \ge \kappa_d R_0^d\left[1+\tfrac a2((1+s)^d-1)\right].
\]
In particular \(R_d(K)\ge R_0(1+c_4 s)\), with \(c_4>0\) fixed. Choose \(\beta\) so small that this exceeds \(R\) for all sufficiently large \(x\), using \(R/R_0=(x/x_0)^{1/\alpha}=1+(\beta/\alpha+o(1))s\). The whole event then costs at least \((a/2)e^{-x+\beta x^q}\) and implies \(R_j(K)\ge R_d(K)\ge R\) for all \(j\). This proves the lower half of (1). Notice that the lower bound is not just the large-inball rate \(e^{-x}\); decreasing its radius before using the outside layer is what yields the positive correction.

## 4. Typical hyperplane cells and Voronoi spatial maxima

For hyperplane mosaics, [Hug–Schneider (2007), Lemma 3.1, PDF p.7](https://link.springer.com/content/pdf/10.1007/s00454-007-1340-9.pdf#page=7) represents the typical cell (placed at a lowest vertex) as the zero cell intersected with an independent simplicial cone. This gives the upper inequality in (1) for every \(R_j\). Conversely, the usual volume-bias formula for translation-invariant tests, stated immediately after their (9), gives \(\mathbb P_{\rm typ}(A)=\lambda_{\rm cell}^{-1}\mathbb E_0[{\bf1}_A/|K|]\) for any translation-invariant event \(A\). On the zero-cell event \(R_j\ge R,\ K\subset MRB\), the inverse volume is at least \(1/(\kappa_d(MR)^d)\). The excluded probability is \(O(e^{-2x})\) by the radius trim, and the polynomial loss contributes only \(O(\log x)=o(x^q)\). This proves the typical-cell lower inequality and also yields the quantile statement by inversion. Otto's transformed-process convergence is prior; the new statement there is only the order of the raw centering correction.

For Voronoi spatial maxima in the cube, the upper bound follows from (1) by the Mecke formula for nuclei and a union bound, since the cube has mean \(\lambda n\) nuclei. For the lower bound use \(x=\log n+c_1(\log n)^q\) with \(0<c_1<\beta\) from §3, and define \(R_0,R_1\) as there for the Voronoi representation. Place \(\asymp n/R_1^d\asymp n/\log n\) disjoint subcubes of side \(6R_1+4\) entirely inside the window. In each, require exactly one point \(z\) in the unit ball about its center and no other point in \(B(z,2R_0)\). For large \(n\) that ball contains the test unit ball. Conditional on the first requirement and on \(z\), the latter void costs at least \(e^{-x_0}\), since outside the unit test ball a Poisson process of intensity \(\lambda\) remains. Recenter to \(z\) and use (3); all tests for membership at \(z+R_1u\) only inspect \(B(z,2R_1)\), fully inside the subcube. With conditional probability at least \(a/2\) this gives the volume threshold in §3, independent of anything outside the subcube. Thus disjoint trials, each succeeding with probability at least \(c_5e^{-x+\beta x^q}\), have a total mean tending to infinity because \((\beta-c_1)(\log n)^q\) dominates \(\log\log n\). At least one succeeds with probability tending to one. That same cell attains the normalized lower threshold for all the intrinsic radii. \(\square\)
