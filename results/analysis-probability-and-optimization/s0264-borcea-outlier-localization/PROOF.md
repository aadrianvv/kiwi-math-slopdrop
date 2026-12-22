# A degree-free bound for Borcea's mean-deviation problem via analytic capacity

Research draft, 17 December 2026. Author-independent proof and novelty review pending. The absolute constant in this result is not the conjectured sharp constant one.

Let \(P\) be a degree-\(n\) complex polynomial, \(n\ge2\), with zeros \(z_j\) counted with multiplicities. Write \(d(a)=\min_{P'(\zeta)=0}|a-\zeta|\) for a root \(a\), \(h(P,P')=\max_{P(a)=0}d(a)\), and \(\sigma_p(P)=\inf_{c\in\mathbb C}(n^{-1}\sum_j|z_j-c|^p)^{1/p}\) for \(p>0\).

**Theorem.** There is an absolute \(C<\infty\) such that
\[
 h(P,P')\le C\,\sigma_1(P)
\quad\text{for every degree and every complex polynomial.}
\tag{1}
\]
More precisely, for any center \(c\), let \(M_1=n^{-1}\sum_j|z_j-c|\), \(D=|a-c|\), and \(m(a)=\#\{j:|z_j-c|>D/2\}\). Whenever \(D\ge C M_1>0\),
\[
d(a)\le C\,D\,m(a)/n.
\tag{2}
\]
There is also a first-order growth division across \(p=1\): for \(0<p<1\), the optimal all-polynomial comparison constant in degree \(n\) satisfies
\[
 n^{1/p-1}\le
 \sup_{\deg P=n,\,\sigma_p(P)>0}\frac{h(P,P')}{\sigma_p(P)}
 \le C n^{1/p-1}.
\tag{3}
\]
Thus the extra logarithmic factor in the known general upper comparisons is not necessary, including at the endpoint \(p=1\). This is not the sharp normalized Borcea conjecture for \(1\le p<2\).

## 1. A contour around a pole using analytic capacity

For a finite positive atomic measure \(\nu\) on \(\mathbb C\), put \(F(z)=\int(z-w)^{-1}\,d\nu(w)\), so \(F\) is rational with simple poles at the distinct atoms and \(F(\infty)=0\). Use the absolute constant \(C_T\) in Tolsa's weak estimate
\[
 \gamma\bigl(\{z:C_*\nu(z)>\lambda\}\bigr)
 \le C_T\,\|\nu\|/\lambda .
\tag{4}
\]
Here \(C_*\nu(z)=\sup_{\varepsilon>0}|\int_{|w-z|>\varepsilon}(z-w)^{-1}d\nu(w)|\), and the inequality is needed only for compact subsets of the displayed set. This follows by combining the weak estimate for \(\gamma_+\) in Tolsa's [*On the analytic capacity \(\gamma_+\)*](https://ddd.uab.cat/pub/artpub/2002/115175/indunimatjou_a2002v51n2p317.pdf) with \(\gamma\lesssim\gamma_+\) in his [2003 Acta paper](https://doi.org/10.1007/BF02393237). Both hypotheses allow arbitrary finite Radon measures; this application uses only the positive atomic case. Their combination with the exact maximal-transform convention is also written explicitly in Melnikov–Tolsa, [*Estimate of the Cauchy integral over Ahlfors regular curves*](https://mat.uab.cat/~xtolsa/birk4.pdf), equation (13) and the following paragraph. In particular \(C_*\nu\ge |F|\) off the atoms.

Pick \(t>0\) not a modulus of a nonzero finite critical value of the rational map \(F\) (finitely many excluded). The level \(\{|F|=t\}\) is a compact smooth embedded one-manifold, disjoint from poles, hence a finite union of Jordan curves. For any atom \(a\), the component of the open spherical superlevel \(\{|F|>t\}\) that contains its pole is bounded because \(F(\infty)=0\). Its outer boundary is one of the Jordan curves; equivalently it is the outermost level boundary of that component. Let \(\Gamma\) be this curve and \(\Omega\) its bounded Jordan interior. It contains \(a\), whether or not the original component or other nested superlevel components have holes.

On \(\Gamma\), \(C_*\nu\ge t>t/2\); therefore \(\gamma(\Gamma)\le 2 C_T\|\nu\|/t\). For a Jordan curve,
\[
 \operatorname{diam}\Gamma\le4\gamma(\Gamma).
\tag{5}
\]
Indeed the conformal map of its unbounded exterior to the unit disk, taking infinity to zero, has positive first \(1/z\) coefficient \(q\) after normalization. That coefficient equals \(\gamma(\Gamma)\): compose any admissible bounded holomorphic function with the exterior uniformization and use Schwarz–Pick at zero for one direction, and use the uniformization itself for the other. For \(w\in\Gamma\), the map \(z\mapsto q/(g(z)-w)\) of the disk is univalent, normalized to derivative one at zero up to a phase, where \(g\) is the exterior inverse map (meromorphic with coefficient \(q/z\) near zero). It omits \(q/(v-w)\) for any other \(v\in\Gamma\); Koebe's quarter theorem implies \(|v-w|\le4q\). This proves (5). The closed Jordan interior lies in the convex hull of its boundary (maximal real linear functionals occur on the boundary), whose diameter equals that of the boundary. Consequently the entire \(\overline\Omega\) lies within \(8C_T\|\nu\|/t\) of \(a\). The conclusion does not assume an area bound for the superlevel set or an absolute-value potential estimate and does not apply (4) at atoms.

## 2. Far roots

Translate and rotate so \(c=0\) and \(a=D>0\). Set \(\nu=\sum_{|z_j|>D/2}\delta_{z_j}\) and let \(F\) be its Cauchy transform; write
\[
 \frac{P'(z)}{P(z)}=F(z)+B(z),\qquad
 B(z)=\sum_{|z_j|\le D/2}\frac{1}{z-z_j}.
\]
For \(|z-a|\le D/4\) and any bulk \(z_j\), \(\Re(z-z_j)\ge D/4\) and \(|z-z_j|\le7D/4\). Thus \(B\) is holomorphic on a neighborhood of this disk and
\[
 \Re B(z)\ge\frac{4(n-m)}{49D}\ge\frac{2n}{49D}
 \quad\text{if }m\le n/2.
\]
Also \(m/n\le2 M_1/D\). Choose a regular \(t\in[n/(200D),n/(100D)]\), strictly between endpoints if desired. The atom \(a\) belongs to \(\nu\), and §1 supplies \(\Gamma,\Omega\) with \(\overline\Omega\subset\overline B(a,K mD/n)\), \(K=1600 C_T\). For \(D\ge C M_1\) with an absolute \(C\) large enough, \(m\le n/2\), and \(K mD/n\le D/4\) (for example \(C\ge\max(4,8K)\)). On \(\Gamma\), \(|F|=t<|B|\). Hence the change of argument of \(B+F\) on \(\Gamma\) equals that of \(B\), which is zero because it has positive real part throughout the enclosed disk. By the meromorphic argument principle \(B+F=P'/P\) has as many zeros as poles inside \(\Omega\), counted with orders. It has at least the pole at \(a\): the logarithmic derivative has a simple pole at each distinct root with its positive multiplicity as residue, and these poles cannot be canceled by the bulk term. Therefore a zero of \(P'/P\), in particular a critical point of \(P\), lies at distance at most \(K mD/n\) from \(a\). This proof also works for arbitrary positive finite atomic weights, with total mass replacing \(n\) and outlier mass replacing \(m\), where the stated critical point is a zero of the resulting Cauchy transform; nearest-root critical points arising from repetitions need not be invoked.

If \(p>1\) and a center satisfies \(n^{-1}\sum_j|z_j-c|^p=M_p^p\), then \(M_1\le M_p\) and \(m/n\le(2M_p/D)^p\), so \(d(a)\le C 2^p M_p^p D^{1-p}\) for \(D\ge C M_p\). In particular the conjectural bound with constant one holds for this far-root regime once \(D/M_p\) exceeds a fixed threshold depending on \(p>1\). The comparison (1), not this subsidiary implication, is the main claim.

## 3. Near roots and sharp subunit exponent

Let \(A=\operatorname{diag}(z_j-c)\) and let \(J\) be any isometry onto the orthogonal complement of \(n^{-1/2}(1,\dots,1)\). The characteristic polynomial of \(J^*AJ\) is \(P'(c+z)/(n\,\operatorname{lc}P)\). For example, the complementary resolvent formula gives its characteristic polynomial as \(\frac1n\sum_j\prod_{i\ne j}(z-(z_i-c))\). The sum of the moduli of the eigenvalues of a matrix is bounded by its trace norm (take a unitary Schur form and pair its diagonal with diagonal phases). Since multiplication on either side by isometries or their adjoints is a trace-norm contraction, some critical point has \(|\zeta-c|\le\frac{n}{n-1}M_1\le2M_1\). Thus for the roots with \(D<C M_1\), \(d(a)\le(C+2)M_1\). For the far roots (2) gives \(d(a)\le2K M_1\). If \(M_1=0\), all roots coincide and (1) is immediate. Minimize in \(c\) to prove (1).

For \(0<p<1\), subadditivity of the \(p\)-th power gives \(M_1(c)\le n^{1/p-1}M_p(c)\) for every center, and hence the upper half of (3). For \(P(z)=z(z-1)^{n-1}\), the farthest root from the critical set is at distance \(1/n\), and \(\sigma_p=n^{-1/p}\). In fact projection of a center to the real segment \([0,1]\) contracts the two distances, and on the segment \(x^p+(n-1)(1-x)^p\) is concave and has minimum one. This gives the lower half (known elementary example).

## 4. Prior and precise claim

Borcea's 2011 variance problem is stated as Conjecture 1 of Khavinson–Pereira–Putinar–Saff–Shimorin [arXiv:1010.5167](https://arxiv.org/abs/1010.5167). Its \(p=2\) case was established in 2026 independently by [Teng Zhang](https://arxiv.org/abs/2610.02035) and [Bouthat–Fallat](https://arxiv.org/abs/2610.12499), hence all \(p\ge2\). The all-degree \(p=1\) bound in Lluis Eriksson's 10 December 2026 [*Sharp Phase Transitions, Universal Logarithmic Bounds, and Exact Structural Resolutions of Borcea's L1-Variance Conjecture*](https://airr.science/papers/ARR-2026-6G4VMGFC1Z9SVA3M/), Theorem 2.4, is of order \(\sigma_1(P)\log n\); its exact normalized constant-one instances and perturbative analyses have a different scope. It uses a Cartan cover of an absolute harmonic sum. The present proof removes the degree factor by using the genuinely complex Cauchy transform and weak analytic capacity instead. The previously known lower example for \(p<1\) is credited. No earlier degree-free general \(p=1\) estimate was found in the preliminary search. In particular (1) does not assert the conjecture with sharp \(C=1\) or determine sharp optimal constants for \(1\le p<2\).

An important earlier use of precisely the discrete logarithmic-derivative capacity estimate is Anderson–Eiderman, [*Cauchy transforms of point masses: the logarithmic derivative of polynomials*](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p07.pdf), Annals 163 (2006), Theorems 2.1–2.2 and Theorem B. They use Tolsa's bound to estimate the Hausdorff content of the full superlevel set, with a necessary square-root logarithmic factor in that covering problem. The present transfer does not improve their covering theorem, and does not claim the first application of analytic capacity to logarithmic derivatives. Instead one controls the diameter of a single connected level boundary at an outlying root, and uses its argument count to locate a zero of the full logarithmic derivative.
**Independent overlap and scope.** The exact archived text was first committed at [997c8c5d](https://github.com/aadrianvv/kiwi-math-slopdrop/commit/997c8c5d5077c7e857d45df8db346007f46c5564), December 17, 2026 at 21:26:25 UTC. [Teng Zhang, Hexagon 2612.04066v1, December 18, 2026](https://hexagonmath.org/2612.04066v1) subsequently published a stronger sharp constant-one result which subsumes the degree-independent upper bound and implies the subunit-exponent consequence. We retain this separate proof and local outlier-count estimate; do not claim the sharp conjecture or establish priority of first public accessibility from Git metadata alone.
