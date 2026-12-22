# Nowhere-dense spectral sets would require singular continuous diffraction

**Theorem.** Let \(A\subset\mathbb R^d\) be bounded measurable with \(|A|>0\), let \(E\) be any bounded closed envelope of \(A\) modulo null sets, and suppose \(\sigma\) is a positive locally finite measure with
\[
  1_A*\sigma=1\quad\text{a.e.},\qquad \sigma(\{0\})=1.
\]
Write \(\sigma_{\mathrm{sc}}\) for its singular continuous part (nonatomic and singular with respect to Lebesgue measure). If \(E\) is nowhere dense, then
\[
  1_{E\setminus A}*\sigma_{\mathrm{sc}}\ \ge 1
  \qquad\text{a.e. on }A .
  \tag{1}
\]
For any bounded closed envelope \(E\), if \(\sigma\) is reflection symmetric, we have \(|A\cap\partial E|\le |E\setminus A|\).

Every bounded spectral \(A\) has such a symmetric anchored weak tiler from the diffraction of **any** of its spectra. In particular a bounded measurable nowhere-dense spectral set would occupy at most half the volume of its essential closed support, and its diffraction in the Lev–Matolcsi construction must have a nonzero singular continuous part. Thus neither pure-point diffraction nor a mixture of pure-point and absolutely continuous diffraction is possible for such a spectrum. The pure-point exclusion includes all regular Euclidean model-set spectra, in arbitrary internal dimension.

**Original scope.** [Kolountzakis–Lev–Matolcsi, §7.1](https://arxiv.org/pdf/2209.04540v3#page=17) ask whether a bounded nowhere-dense set of positive measure can be spectral. They note the one-dimensional negative answer via periodicity and prove weak-tiling obstructions for closed symmetric Cantor sets (Theorem 1.8) and a particular nonproduct planar construction (§6.2). The results here also apply to genuinely measurable representatives, but do not settle the literal higher-dimensional question for sets that are thin inside their closed supports and have singular continuous diffraction. The compact-case consequence below in particular subsumes those closed Cantor examples, and is the closed-set counterpart of [Lev–Matolcsi, Theorem 3.6](https://arxiv.org/pdf/1904.12262#page=12) for open sets.

## 1. Remove atoms before passing to the boundary

Choose a Borel representative \(A\subset E\); changes on null sets preserve all the a.e. convolution statements by Tonelli. Decompose
\(\sigma=\sigma_{\mathrm{pp}}+\sigma_{\mathrm{ac}}+\sigma_{\mathrm{sc}}\) into atoms, an absolutely continuous part, and a singular continuous part. Set
\[
    U(x)=(1_A*\sigma_{\mathrm{ac}})(x)+(1_E*\sigma_{\mathrm{sc}})(x).
\]
The first term is continuous: write it as \(\int_A h(x-a)\,da\) for the locally integrable density \(h\) and use \(L^1\) continuity of translation on a common compact truncation. The second term is upper semicontinuous: for \(x_n\to x\), the integrands \(1_E(x_n-t)\) have a common compact support in \(t\), and closedness gives their pointwise upper limit at most \(1_E(x-t)\). Apply reverse Fatou against the positive locally finite measure. Thus \(U\) is upper semicontinuous.

Fix a bounded open observation region \(O\); all shifts that can contribute to convolution by \(1_E\) there lie in the compact set \(\overline O-E\). Given \(\varepsilon>0\), choose finitely many atoms \(t_1,\ldots,t_s\) whose removal leaves total atomic mass less than \(\varepsilon\) in that compact set. On the open set \(O\setminus\bigcup_{j=1}^s(E+t_j)\), the contribution from those atoms is zero and the remaining atomic contribution to \(1_A*\sigma\) is at most \(\varepsilon\). Since \(A\subset E\), this gives \(U\ge1-\varepsilon\) a.e. there.

For each \(j\), the set \(E+t_j\) is closed; its boundary is nowhere dense. As \(E\) is nowhere dense in this part of the proof, the finite union is nowhere dense and the indicated open set is dense in \(O\). Its full-measure subset on which the inequality holds is also dense in \(O\), so upper semicontinuity gives \(U\ge1-\varepsilon\) everywhere on \(O\). The general boundary analogue is proved separately in §2 using the entire weak complement measure.

Letting \(\varepsilon\) decrease and \(O\) exhaust the space gives \(U\ge1\) everywhere for nowhere-dense \(E\). On \(A\) the origin atom in \(\sigma\) already supplies full coverage, so \(1_A*\sigma_{\mathrm{ac}}=1_A*\sigma_{\mathrm{sc}}=0\) a.e. there. Subtract these two terms from \(U\ge1\) to obtain (1) on \(A=A\cap\partial E\). No discreteness of the support of the pure-point part was used; its atoms may be dense. This also shows that \(1_E*(\sigma_{\mathrm{ac}}+\sigma_{\mathrm{sc}})\ge1\) everywhere. In particular the nonatomic part has uniform lower asymptotic density at least \(1/|E|\): for \(E\subset B_C(0)\), integrate the inequality on any \(B_R(z)\) and bound the integral above by \(|E|(\sigma_{\mathrm{ac}}+\sigma_{\mathrm{sc}})(B_{R+C}(z))\).

If \(\sigma\) is symmetric, so is \(\sigma_{\mathrm{sc}}\). For \(B=E\setminus A\), integrate (1) and use symmetry, Tonelli and \(\sigma_{\mathrm{sc}}\le\sigma\):
\[
 |A|\le \int_A 1_B*\sigma_{\mathrm{sc}}\,dx
     =\int_B1_A*\sigma_{\mathrm{sc}}\,dx
     \le\int_B1_A*\sigma\,dx=|B|.
\]
The essential closed support \(E=\operatorname{supp}(1_A\,dx)\) avoids dependence on added null sets. It is contained in the closure of any nowhere-dense representative, hence is also nowhere dense.

## 2. Arbitrary closed envelopes and closed weak tiles

For a general bounded closed \(E\), put \(\nu=\sigma-\delta_0\), so \(1_A*\nu=1-1_A\) a.e. By the same upper semicontinuity argument, \(1_E*\nu\) is upper semicontinuous. It is at least one a.e. on \(E^c\), and hence at least one on \(\overline{E^c}\). Since \(1_A*\nu=0\) a.e. on \(A\), we have \(1_{E\setminus A}*\nu\ge1\) a.e. on \(A\cap\partial E\). If \(\sigma\) is symmetric, use \(1_B*\nu\le1_B*\sigma\) and the symmetric bound \(\int_A 1_B*\sigma=|B|\) to get \(|A\cap\partial E|\le|B|\). In particular, if \(A\) agrees a.e. with a bounded closed set \(E\), then \(|\partial E|=0\), even without symmetry (the convolution of the null difference by \(\nu\) is zero a.e.). This proves the claimed all-dimensional compact-case obstruction directly.

## 3. Spectral consequence and exact normalization

For an orthogonal spectrum \(\Lambda\) of \(A\), [Lev–Matolcsi, Theorem 3.1 and proof of Theorem 1.5](https://arxiv.org/pdf/1904.12262#page=8) take a vague subsequential limit \(\gamma\) of
\[
  |\Lambda\cap B_R|^{-1}
    \delta_{\Lambda\cap B_R}*\delta_{-(\Lambda\cap B_R)}.
\]
Its Fourier transform is positive and translation bounded, and \(\sigma=\widehat\gamma/|A|\) satisfies the full anchored weak tiling identity. Every finite autocorrelation is even, so \(\gamma,\widehat\gamma,\sigma\) are even. For any such subsequence with a nowhere-dense \(A\), §1 forces \(\widehat\gamma_{\mathrm{sc}}\ne0\). Regular Euclidean model sets have unique volume-normalized autocorrelation and pure-point diffraction ([Richard–Strungaru, Proposition 5.8 and Theorem 5.9](https://arxiv.org/pdf/1606.08831#page=12)). The point-normalized limit here differs only by a positive constant, since a regular model set has positive point density. Thus no such model set is a spectrum of a bounded nowhere-dense positive-volume \(A\).