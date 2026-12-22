# The Dembo–Peres–Rosen–Zeitouni constants on all fixed-period regular planar lattices

[DPRZ (2004), §9 items 2–3, printed p.462](https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p02.pdf#page=30) announce the stationary-covariance formula for large planar lattice disks and propose the universal constants \(d\tan(\pi/d)/(4\pi)\) at maximum degrees \(d=3,4,6\). The [explicit planar counterexamples](dembo-peres-rosen-zeitouni-planar-cover-constants-all-posed-degrees.md) show that the universal conjecture is false. Here we recover its constants on **all fixed doubly-periodic \(d\)-regular cellular planar lattices**, in the toroidal finite-volume convention, with a rigidity statement. This does not claim their lower bound for arbitrary finite regular planar graphs, or a disk-boundary limit. For fixed-period lattices of maximum degree \(d\) with degrees allowed to vary, we instead give the sharp infimum at \(d=3,4,6\), and construct actual planar sequences approaching that smaller value.

### Statements

Let \(\mathscr G\) be a connected locally finite simple graph embedded in the plane, invariant under a rank-two translation lattice with finite cellular quotient on the torus. All edges have unit weight. Let \(v,e\) be the numbers of vertices and unoriented edges of this quotient. Divide by the translation sublattice \(n\mathbb Z^2\) in any fixed period basis, and denote the resulting graph by \(\mathscr G_n\); for large \(n\) it is simple. Let \(H\) be the harmonic period energy matrix defined in §1. Then
\[
  \lim_{n\to\infty}
 \frac{t_{\rm cov}(\mathscr G_n)}{|V(\mathscr G_n)|(\log |V(\mathscr G_n)|)^2}
       =\frac{e/v}{2\pi\sqrt{\det H}}.                                         \tag{1}
\]
Here \(t_{\rm cov}\) is the worst-start expected discrete simple-walk cover time. If the maximum degree is at most \(d\), where \(d\ge3\), then
\[
                   \sqrt{\det H}\le\cot(\pi/d).                               \tag{2}
\]
Equality in (2) forces the embedded periodic graph to be combinatorially the dual of the Euclidean tiling by regular \(d\)-gons. Conversely each such tiling gives equality. These are precisely the honeycomb, square, and triangular primal possibilities for \(d=3,4,6\). In particular when \(\mathscr G\) is \(d\)-regular, (1) is at least \(d\tan(\pi/d)/(4\pi)\), with exactly those equality lattices.

In the nonregular fixed-period class the lower bound is \((e/v)\tan(\pi/d)/(2\pi)\); since \(e>v\), every fixed graph gives strictly more than \(\tan(\pi/d)/(2\pi)\). Nevertheless for \(d=3,4,6\) the latter value is the exact infimum over these lattices. It is also an upper bound on the liminf over genuine finite simple planar graphs of maximum degree exactly \(d\). We do not prove a matching infimum in that unrestricted finite-planar class.

## 1. Period energies and planar duality

Orient one representative of each edge in the finite cellular torus quotient. In representatives of the vertices, an edge has a deck increment \(t_e\in\mathbb Z^2\), from the tail's representative to the translate of the head's representative to which it is joined. Define
\[
 p^\top H p=\min_{\phi}\sum_{e}
 \bigl(p\cdot t_e+\phi(\operatorname{head}e)-\phi(\operatorname{tail}e)\bigr)^2 .
\]
Equivalently this minimizes squared norm among closed real one-forms with period covector \(p\); the minimizing form \(u_p\) is divergence-free by stationarity under adding gradients. The norm is positive for \(p\ne0\) since primal edge cycles realize both torus periods. We allow loops, parallel edges, and repeated face-boundary entries in the finite cellulation, which do not affect these assertions. Changing representatives only changes the corrector \(\phi\).

On the dual cellular graph orient each crossing edge \(e^*\) so the ordered pair \(e,e^*\) has positive crossing sign. The unit-weight discrete Hodge star sends a harmonic form \(u\) to \(u^*(e^*)=u(e)\), which is harmonic: primal divergence becomes dual closedness, and primal closedness becomes dual divergence. It preserves energy. Here is the normalization of the period relation, a special case of the discrete bilinear identity (see [Lam–Lo–Yuen 2025, Proposition 3.1](https://arxiv.org/pdf/2506.02317#page=11)). If a closed primal form \(u\) has periods \(p\), the dual 1-cycle \(\sum_e u(e)e^*\) has intersection \(a^\top p\) with a primal cycle of homology \(a\). Hence its homology vector is \(-Jp\), with \(J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\). Consequently if a closed dual form has periods \(q\), the primal-dual edge pairing is \(p^\top Jq\).

Apply this to \(u_{p'}\) and \(u_p^*\), with dual periods \(q\). The pairing is \(p'^\top H p=p'^\top Jq\), so \(q=-JHp\). Since dual energy equals primal energy, if \(H^*\) is the dual period matrix, \(q^\top H^*q=p^\top H p\). Taking determinants gives \(\det H^*\,\det H=1\).

## 2. Polygon areas force the conductivity bound

Map lifted dual vertices to \(\mathbb R^2\) by integrating the vector of the two dual harmonic forms with coordinate periods. Their period vectors are the standard coordinate translations. Give every edge its straight image and extend across faces by a polygonal fan, allowing overlapping or degenerate image polygons. The induced map of tori has degree one by its action on the periods. After applying any \(L\in\mathrm{SL}_2(\mathbb R)\), the image polygons still have total signed area one: integrate the constant target area form over the oriented face fans. The sum of squared side lengths, counting each dual edge once, is \(\operatorname{tr}(LH^*L^\top)\).

For a cyclic polygon of \(k\ge3\) vertices \(z_j\in\mathbb C\), signed area and squared edge sum satisfy
\[
        \mathcal A \le \frac14\cot(\pi/k)\sum_{j=0}^{k-1}|z_{j+1}-z_j|^2.        \tag{3}
\]
This is the classical discrete Wirtinger–polygon inequality in algebraic-area form, cf. [Kwong (2024), §1](https://doi.org/10.1112/mtk.12238). Indeed for the Fourier mode \(e^{2\pi i \ell j/k}\) the area and squared side sum are \(k\sin(2\pi\ell/k)/2\) and \(2k(1-\cos(2\pi\ell/k))\). Both forms are diagonal in the modes, and the largest ratio over nonconstant modes is \(\frac14\cot(\pi/k)\), uniquely at \(\ell=1\). This proves (3) without any simplicity or convexity assumption, and equality is collapse to a point or a positively oriented regular \(k\)-gon. A one- or two-edge closed face has area zero, so it satisfies the weaker bound with coefficient for \(d\ge3\).

Every dual face has boundary length equal to its primal vertex degree, at most \(d\). Summing (3) counts the squared side lengths of each edge twice. Taking \(L=(\det H^*)^{1/4}(H^*)^{-1/2}\) gives
\[
               1\le \tfrac12\cot(\pi/d)\operatorname{tr}(LH^*L^\top)
                 =\cot(\pi/d)\sqrt{\det H^*}.
\]
This proves (2). For equality every noncollapsed face has \(d\) sides and is a positively oriented regular \(d\)-gon. Some face is noncollapsed since the signed area sum is one. Noncollapse and a common side length propagate across shared edges through the connected face adjacency graph. Triangulate each image face by an interior fan. Interior preimages of a generic point all have positive degree, so degree one forbids any overlap of face interiors. Around a source vertex the consecutive positively oriented wedges turn by a positive integral multiple of \(2\pi\); a multiple larger than one would give overlapping interiors. Hence they turn exactly once, and the map is a local homeomorphism also across edges and vertices. With degree one it is a homeomorphism, realizing an edge-to-edge regular tiling. The valence \(2d/(d-2)\) is integral only for \(d=3,4,6\). Conversely, the usual regular tilings have harmonic coordinate forms, since their equal-length outgoing edge vectors sum to zero. Scale to unit period area and use the exact polygon equality (or compute their matrices directly) to obtain equality in (2).

## 3. From the acoustic Fourier mode to the actual cover time

We give details to ensure a finite number \(v\) of sites per period introduces no erroneous Green coefficient. The following applies also to fixed positive periodic edge conductances, with the corresponding weighted energy \(H\). The counting-measure Laplacian in the Bloch fiber \(\theta\) has energy
\[
                        \sum_e c_e\bigl|e^{i\theta\cdot t_e}u_{\operatorname{head}e}
                                         -u_{\operatorname{tail}e}\bigr|^2 .
\]
It is positive definite away from \(\theta=0\) modulo \(2\pi\), since a vector of zero energy must be parallel-constant and every deck period is realized by edge paths. At zero its kernel is the single constant vector, with separated remaining eigenvalues. Perturbation of this simple eigenvalue gives a normalized eigenvector
\(v^{-1/2}(1+i\phi_\theta)+O(|\theta|^2)\), where the phase is chosen by making the sum positive and \(\phi_\theta\) is real linear in \(\theta\). The latter follows since the matrix at \(-\theta\) is the conjugate of that at \(\theta\). Expanding the quadratic energy gives
\[
              \lambda_0(\theta)=v^{-1}\theta^\top H\theta+O(|\theta|^3),
 \qquad       (\Pi_0(\theta))_{ij}=v^{-1}+O(|\theta|).
\]
For the eigenvalue, the expansion of the actual eigenvector bounds it below by the minimum over correctors, and the trial vector using the minimizing linear corrector bounds it above by the same quadratic plus \(O(|\theta|^3)\). These are the standard acoustic perturbation ingredients of [Kotani–Shirai–Sunada (1998)](https://doi.org/10.1006/jfan.1998.3322); the cancellation between the two displayed factors is what controls the GFF.

Thus each entry of the inverse-symbol matrix differs from the scalar \(1/(\theta^\top H\theta)\) by \(O(|\theta|^{-1})\) near zero, and the remaining inverse entries are bounded away from zero frequency. Compare to a scalar lattice Laplacian with symbol \(2\sum_\ell b_\ell(1-\cos(\theta\cdot d_\ell))\), \(b_\ell>0,\ d_\ell\in\mathbb Z^2\), and \(\sum b_\ell d_\ell d_\ell^\top=H\), including the two coordinate directions. Such a representation is elementary: subtract a small positive coefficient of \(e_1e_1^\top\), use two nearby rational slopes bracketing the ratio of the residual \(H_{12}/H_{11}\) with total first-column weights realizing the first two matrix entries, and fill the remaining positive vertical coefficient with \(e_2e_2^\top\). The positive remainder is assured by \(H_{22}>H_{12}^2/H_{11}\) after the small subtraction. Clearing denominators of each rational direction changes its coefficient, not its rank-one term. The difference of the reciprocal symbols is again \(O(|\theta|^{-1})\), summable with bounded normalized sum on the two-dimensional \(2\pi/n\)-frequency grids. The zero fiber's pseudoinverse optical contribution is \(O(n^{-2})\).

For the scalar comparison walk its mean-zero Green kernel is
\[
       \frac1{2\pi\sqrt{\det H}}\log\frac{n}{1+|x-y|_T}+O(1).
\]
One proof uses the scalar heat kernel and periodization, as in the [degree-six companion, §1](dembo-peres-rosen-zeitouni-planar-cover-constants-all-posed-degrees.md). More explicitly the Fourier exponent is \(\theta^\top H\theta+O(|\theta|^4)\); matching to the Gaussian on \(\mathbb R^2\) gives uniform \(O(t^{-2})\) error at time \(t\ge1\). The kernel satisfies \(p_t(w)\le C(1+t)^{-1}\exp[-c\min(|w|^2/(1+t),|w|)]\) by a half-time convolution and coordinate Chernoff, with bounded jump lengths. Up to \(n^2\) the time integral of the nonprincipal periodic images is bounded by the integral of \(C(1+t)^{-1}e^{-c\min(n^2/(1+t),n)}\); after \(n^2\) the centered torus kernel has integrable bound \(Cn^{-2}e^{-ct/n^2}\) by its Fourier spectrum. Integrating the principal Gaussian over \(1\le t\le n^2\) gives the formula uniformly, splitting at \(t=1+|x-y|_T^2\). The inverse-symbol comparison proves the same formula entrywise for the original graph and all sites within cells.

Write \(g=1/(2\pi\sqrt{\det H})\). By the entrywise estimate a Gaussian union bound gives leading expected maximum at most \(2\sqrt g\log n+o(\log n)\). For the lower, restrict to one site type and compare its mean-zero covariance with that of the standard square torus field multiplied by \(g/(1/(2\pi))\), entrywise up to \(O(1)\). Sudakov–Fernique after adding independent fixed-variance noises costs \(O(\sqrt{\log n})\), and gives the matching lower using the standard torus expected maximum. The latter follows, for example, from [DPRZ Theorem 1.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p02.pdf#page=2) and [Ding Theorem 1.1](https://arxiv.org/pdf/1103.4402#page=2): the probability cover limit on the transitive torus gives uniformly integrable normalized times via geometric restarts, the Green estimate bounds hitting times by \(O(n^2\log n)\), and Ding yields its \(2\sqrt{1/(2\pi)}\log n\) Gaussian maximum. Pinning at any vertex subtracts a centered common value, preserving expected maximum. All resistance differences in our graph are \(O(\log n)\), so \(t_{\rm hit}=O(n^2\log n)\), while [Ding–Lee–Peres](https://annals.math.princeton.edu/2012/175-3/p08) and the maximum lower give \(t_{\rm cov}\gtrsim n^2\log^2n\). Thus the original walks meet Ding's hypotheses (bounded degree and negligible hitting times) and \(t_{\rm cov}\sim |E(\mathscr G_n)|\,4g(\log n)^2\). With \(|V(\mathscr G_n)|=vn^2\) this gives (1). In deck coordinates the stationary step covariance is \(H/e\) by the harmonic-coordinate martingale, so (1) also has exactly the normalization of the covariance formula DPRZ announced for the different disk convention. We do not claim that normalization, ordinary Fourier asymptotics, or the area inequality as new.

## 4. Sharp irregular fixed-period infimum and improved planar examples

The degree-four planar upper bound \(1/(2\pi)\) and its explicit one-direction Green calculation were already obtained in the earlier [degree-four sparse-periodic companion](dembo-planar-degree-four-sparse-periodic-cover-envelope.md). The general variational lower bound above and the upper constructions at degrees three and six are distinct.

Start with the unweighted honeycomb, square, or triangular lattice of degree \(d=3,4,6\), and take large \(L\)-by-\(L\) period cells. Replace the conductance on a nonempty bounded number of selected edge orbits per period by \(1/2\), to be realized by subdivision. Choose the selected set invariant under the pillow involution: on the square/triangular cell grid use horizontal edges with left endpoint congruent to \(0\) or \(-e_1\) modulo \(L\); for the honeycomb \(U_v,V_v\) representation of the companion use the port-joining edge at \(v\equiv0\bmod L\). All original degrees are unchanged, and the degree after later adding pendant paths at the subdivision points is at most \(d\).

Let \(H_0,H_L\) be the baseline and weakened energy matrices in the \(L\)-period basis. The baseline matrix is the same as in the original period basis, because baseline harmonic increments scale by \(1/L\) and there are \(L^2\) copies of the original cell, and \(\sqrt{\det H_0}=\cot(\pi/d)\). At fixed period \(p\) the baseline harmonic drops \(\delta\) on the selected edges satisfy \(\|\delta\|=O(|p|/L)\). For any competing corrector let \(x\) be its change of drops on just those edges. Orthogonality to baseline harmonic forms and the fact that the full gradient energy dominates \(\|x\|^2\) show that the weakened energy is at least
\[
        p^\top H_0p+\|x\|^2-\tfrac12\|x+\delta\|^2
                         \ \ge\ p^\top H_0p-\|\delta\|^2 .
\]
Thus \(H_L=H_0+O(L^{-2})\). Subdivide and attach an independent length-\(b\) pendant path at each subdivision, with integer \(b\) fixed. Tracing back to the original vertices gives exactly the weakened weighted lattice. The added conditional Gaussian errors have bounded variance \(b+1/2\), as in the repeated local construction of the degree-four note, so the GFF coefficient remains \(g(H_L)\). Equivalently the electrical period energy is unchanged by eliminating these finite attached features. Every modification adds the same number of edges and vertices; hence the edge-to-vertex ratio tends to one as \(b\to\infty\) for each fixed \(L\). By first making \(L\) large and then \(b\) large, the constant in (1) approaches \(\tan(\pi/d)/(2\pi)\), proving the infimum in the fixed-period class.

The same upper constants hold for genuine planar graphs: use square-period tori of base side \(2Ln\), take the inversion pillow quotient of the weighted core, then subdivide and attach the pendant paths in the quotient. The simplicity, planarity, maximum degrees and paired edge lifts, except the four deleted exchanged edges for the honeycomb, are exactly those verified in the [degree-four](PROOF.md) and [degree-three/six](dembo-peres-rosen-zeitouni-planar-cover-constants-all-posed-degrees.md) constructions. The periodic Green asymptotic just proved applies to the weighted core on the torus. Inversion is coordinate negation with at most a bounded change of cell label depending on site type. Even projection and multiplication by \(\sqrt2\) give the quotient field (fixed deleted edges have zero even difference). Its diagonal image term is therefore \(g(H_L)\log[n/(1+|2x|_T)]+O(1)\); the bounded cell shifts cost \(O(1)\). The four-fixed-point bands and the macroscopic interior-patch comparison from those notes give the same leading expected maximum \(2\sqrt{g(H_L)}\log n\), unchanged by the bounded-variance decorations. Only \(O_{L,b}(1)\) vertices and edges differ from the literal half-torus counts. The hitting and cover comparison of §3 again applies, so the planar constant is the same. A diagonal choice of successively large \(L,b,n\) gives the stated planar liminf upper, not a universal planar lower.

Targeted searches found the discrete Hodge, polygon inequality, crystal local limit, and DPRZ covariance antecedents named above, but not this sharp variational combination or the fixed-period equality classification.