# Spectral product factors from uniqueness of the weak complement tiling

**Result.** Let \(A\subset\mathbb R^d\) be a bounded measurable lattice tile for \(\mathcal L\). If its only positive weak complement tiling is \(\delta_{\mathcal L\setminus\{0\}}\), then for every bounded measurable \(B\subset\mathbb R^m\) of positive measure, spectrality of \(A\times B\) implies spectrality of \(B\). More precisely, every product spectrum has a weak translate limit for which any two distinct points whose second-coordinate difference is not a Fourier zero of \(1_B\) differ in their first coordinates by a nonzero vector of \(\mathcal L^*\).

Every parallelohedron for which every belt has six facets has this weak-tiling uniqueness property. Thus the product-factor assertion holds for these parallelohedra in every dimension, in particular for generic lattice Voronoi cells, and for their finite affine products. A geometrically more flexible sufficient condition is that the neighbor vectors of those facets all of whose ridges belong to six-belts generate the face-to-face lattice.

**Scope and priority.** [Kolountzakis–Lev–Matolcsi, *Spectral sets and weak tiling*, §7.2](https://arxiv.org/pdf/2209.04540v3#page=17) ask whether a spectral product \(A\times B\) with \(A\) a convex body forces \(B\) spectral; their Theorem 1.6 already forces \(A\) spectral. [Greenfeld–Lev, *Spectrality of product domains and Fuglede's conjecture for convex polytopes*, Theorems 1.1–1.2](https://arxiv.org/pdf/1801.02164#page=2) cover a planar polygon or interval factor; [Kitamura's exact three-dimensional theorem](https://github.com/KitaKen1/klm-7-2-spectral-product-3d/blob/2874890904e117df17d8abf1dd27254eebfb2829/lean/SpectralProduct3DFC.lean#L20962-L20966) covers all convex first factors in dimension three. The new class here has no dimension bound but imposes the stated facet condition. The general question for a convex first factor remains open. [Somlai, Theorem 2](https://arxiv.org/pdf/2410.19138#page=2) refutes the unrestricted measurable version, not this convex question. The distinct hypothesis in [Kolountzakis–Lai–Lai–Li, Theorems 1.2 and 1.5](https://arxiv.org/pdf/2607.01500#page=3) controls the entire first-factor Fourier-zero set by a subgroup or uses special finite unions of intervals. We instead obtain a subgroup restriction on the pairs surviving in one weak limit of an arbitrary product spectrum. This is about orthogonal spectra, not general exponential Riesz bases.

## 1. Project a weak tiler, then go back to frequency space

Use \(\widehat f(\xi)=\int e^{-2\pi i x\cdot\xi}f(x)\,dx\), and \(\delta_S=\sum_{s\in S}\delta_s\) for a discrete set. For bounded measurable \(C\), write \(g_C=1_C*1_{-C}\) and \(\Delta(C)=\{g_C>0\}\). The function \(g_C\) is nonnegative, continuous and compactly supported. A full anchored weak tiler of \(A\) is a positive locally finite measure \(\sigma\) with \(1_A*\sigma=1\) a.e. and \(\sigma(\{0\})=1\). Adding or removing \(\delta_0\) bijects these with weak complement tilings.

Let \(\Lambda\) be a spectrum of \(\Omega=A\times B\), and \(\Lambda_r=\Lambda\cap B_r(0)\) in \(\mathbb R^{d+m}\). Use [Lev–Matolcsi, Theorem 3.1 and the proof of Theorem 1.5](https://arxiv.org/pdf/1904.12262#page=8): there are \(r_n\to\infty\) such that
\[
  \gamma_n=|\Lambda_{r_n}|^{-1}\delta_{\Lambda_{r_n}}*\delta_{-\Lambda_{r_n}}
  \ \longrightarrow\ \gamma
\]
vaguely, \(\gamma,\widehat\gamma\) are positive translation-bounded measures, and \(\sigma_\Omega=\widehat\gamma/|\Omega|\) is a full anchored weak tiler. The restriction of \(\sigma_\Omega\) to \(\Delta(\Omega)=\Delta(A)\times\Delta(B)\) is \(\delta_0\). The autocorrelation \(\gamma\) is even.

Define the measure \(\sigma_A\) by weighting before projecting:
\[
  d\sigma_A(a)=|B|^{-1}\int g_B(b)\,d\sigma_\Omega(a,b).
\]
It is positive and translation bounded, since the weight has compact support. Integrating \(1_\Omega*\sigma_\Omega=1\) on the second coordinate \(y\in B\) and using Tonelli gives \(1_A*\sigma_A=1\) a.e. This is the geometric marginal of [Kolountzakis–Lev–Matolcsi, proof of Theorem 1.7](https://arxiv.org/pdf/2209.04540v3#page=8). On the slice \(a=0\) only \(b\in\Delta(B)\) can have nonzero weight, and there the only atom or measure is the origin of the product. Since \(g_B(0)=|B|\), we get \(\sigma_A(\{0\})=1\). Hence \(\sigma_A=\delta_{\mathcal L}\) by hypothesis.

Let \(0\le\phi\in C_c^\infty(\mathbb R^d\setminus\mathcal L^*)\). Poisson summation gives \(\langle\widehat{\sigma_A},\phi\rangle=0\). To use this identity on the autocorrelation, fix a real smooth compactly supported approximate identity \(\eta_\varepsilon\), put \(f_\varepsilon=1_B*\eta_\varepsilon\), \(\widetilde f_\varepsilon(x)=f_\varepsilon(-x)\), and let \(g_\varepsilon=f_\varepsilon*\widetilde f_\varepsilon\). These functions have a common compact support for small \(\varepsilon\), and uniform convergence \(g_\varepsilon\to g_B\) follows by Cauchy–Schwarz from \(f_\varepsilon\to1_B\) in \(L^2\). The functions \(\widehat g_\varepsilon=|\widehat 1_B|^2|\widehat\eta_\varepsilon|^2\) are nonnegative and even. The product test function \(\widehat\phi\otimes g_\varepsilon\) is Schwartz. Fourier duality and evenness of \(\gamma\) give
\[
 \int \phi(u)\widehat g_\varepsilon(v)\,d\gamma(u,v)
   =\int \widehat\phi(a)g_\varepsilon(b)\,d\widehat\gamma(a,b)
   \longrightarrow |\Omega|\,|B|\langle\widehat{\sigma_A},\phi\rangle=0.
\]
On the right use common compact second support, rapid first-coordinate decay and translation boundedness for convergence. Fatou on the nonnegative left shows that \(\int\phi(u)|\widehat1_B(v)|^2\,d\gamma=0\). Taking a countable collection of such bumps with positive sets covering \(\mathbb R^d\setminus\mathcal L^*\) shows that the open set
\[
  O=\{(u,v):u\notin\mathcal L^*,\ \widehat1_B(v)\ne0\}
\]
has zero \(\gamma\)-mass.

## 2. Turn zero pair density into an exact compatible spectrum

Choose increasing compact sets \(K_j\subset O\) whose interiors exhaust \(O\); an empty \(O\) requires no selection. For fixed \(j\), a nonnegative compactly supported test function inside \(O\) majorizing \(1_{K_j}\) gives \(\gamma_n(K_j)\to0\). The number of ordered pairs in \(\Lambda_{r_n}\) with difference in \(K_j\) is therefore \(o(r_n^{d+m})\), since orthogonality makes \(\Lambda\) uniformly separated and \(|\Lambda_{r_n}|=O(r_n^{d+m})\).

For a center \(z\) chosen uniformly in \(B_{r_n/2}(0)\) and \(r_n>2j\), both members of any pair in \(\Lambda\cap B_j(z)\) are in \(\Lambda_{r_n}\). A given ordered pair can sit in that window for centers of measure at most \(|B_j(0)|\). The fraction of centers detecting any of the bad pairs is thus \(o(1)\). For each \(j\), select \(n=n(j)\) large enough and a center \(z_j\) so that \((\Lambda-z_j)\cap B_j(0)\) has no difference in \(K_j\). Take a weakly convergent subsequence of these translates. The separation constant is uniform, and the limit \(\Lambda'\) is again a spectrum, by [Greenfeld–Lev, §3.3](https://arxiv.org/pdf/1801.02164#page=5). If a distinct pair in the limit had difference in \(O\), it would lie in the interior of a fixed \(K_J\), and approximating pairs would contradict the choice for all large \(j\ge J\). Thus every nonzero difference with second part outside the zero set of \(\widehat1_B\) has first part in \(\mathcal L^*\), and that first part cannot be zero by orthogonality in \(L^2(\Omega)\).

Let \(W\) be a bounded half-open fundamental parallelotope for \(\mathcal L^*\). Then \(|W|=1/|A|\) and \(\Delta(W)\cap(\mathcal L^*\setminus\{0\})=\varnothing\). The preceding pair condition is exactly sufficient for \(W\)-compatibility in [Greenfeld–Lev, Definition 4.1 and Theorem 4.2](https://arxiv.org/pdf/1801.02164#page=8). Their theorem gives that \(B\) is spectral. Their Theorem 4.5 in fact identifies a spectrum for \(B\) by projecting \(\Lambda'\cap((x+W)\times\mathbb R^m)\) to the second factor for almost every \(x\).

## 3. Six-belts force the lattice weak tiler

Write \(A\) centered at zero with its canonical face-to-face lattice \(\mathcal L\), and let \(\sigma\) be any full anchored weak tiler. Thus \(\nu=\sigma-\delta_0\) is a positive weak tiler of \(A^c\). Each facet \(F\) of \(A\) is centrally symmetric and has canonical neighbor vector \(\tau_F\), with \(F-\tau_F=-F\). Set
\[
 T_F=\tau_F+\operatorname{relint}(F-F)=2\operatorname{relint}F,\qquad
 \rho_F=(\nu|_{T_F})*\delta_{-\tau_F}.
\]
It follows from [Lev–Matolcsi, (6.1) and Lemma 6.2](https://arxiv.org/pdf/1904.12262#page=23) that \(1_F*\rho_F\ge1\) relatively a.e. on \(F\).

Here is the local geometric input in the proof of their [Lemma 6.4, Steps 1–3](https://arxiv.org/pdf/1904.12262#page=24). If a ridge \(J\subset F\) lies in a belt of at least six facets and \(F'\ne F\) is the facet incident with \(J\), let
\[
 D'=\operatorname{conv}(F',F'+\tau_{F'}),\qquad S_J=\operatorname{aff}(F)\cap D'.
\]
Then \(S_J\) is full dimensional in \(\operatorname{aff}(F)\), shares \(J\) as a facet with \(F\), and the relative interiors of \(S_J\) and \(F\) are disjoint. Also
\[
   (F+t)\cap \operatorname{relint}(S_J)=\varnothing
      \qquad(t\in\operatorname{supp}\rho_F).
\]
For clarity, the last exclusion uses positivity: the exterior prism \(D'\) is already weakly covered with weight at least one by the \(T_{F'}\)-contributions from its own interior prism, so a translate of \(F\) entering the interior of \(D'\) would deliver strictly positive extra coverage from the disjoint set \(T_F\). The six-belt assumption makes the indicated section of the exterior prism full-dimensional with relative interior inside the exterior prism. Only this part of Lemma 6.4 is needed, not any later argument excluding eight-belts.

Now suppose every ridge of \(F\) lies in a six-belt. For \(t\in\operatorname{relint}(F-F)\), the relative interiors of \(F+t\) and \(F\) intersect. If \(t\ne0\), \(F+t\) also has a relatively interior point outside \(F\), since its support in direction \(t\) strictly exceeds that of \(F\). Inside the relative interior of \(F+t\), choose a segment between these two open sets whose first exit from \(F\) does not hit a face of codimension at least two in \(F\). Such choices exist because there are only finitely many lower-dimensional faces. The segment then crosses some \(J\) in its relative interior and enters \(\operatorname{relint}(S_J)\) just beyond, contradicting the exclusion if \(t\in\operatorname{supp}\rho_F\). As \(\rho_F\) is carried on \(\operatorname{relint}(F-F)\), it is carried on \(\{0\}\). The inequality from Lemma 6.2 gives \(\nu(\{\tau_F\})\ge1\). Any atom of a positive full tiler has mass at most one by evaluating the coverage on its translate of \(A\). Thus \(\sigma(\{\tau_F\})=1\).

For each unit atom of \(\sigma\), recenter \(\sigma\) at that atom and apply the same reasoning. Hence the unit atoms include the subgroup generated by the vectors of all these facets, including both opposite directions. When every ridge lies in a six-belt, these are all facet-neighbor vectors and generate \(\mathcal L\): between any two tile interiors a generic piecewise linear path crosses only relative facet interiors. The same conclusion holds under the stated weaker generator hypothesis. Now \(\sigma\ge\delta_{\mathcal L}\); the latter already gives full coverage. The remainder is zero, since a positive measure with \(1_A*\mu=0\) a.e. vanishes by Tonelli. This proves uniqueness.

A ridge belongs to a six-belt exactly when it is incident with three tiles, by the usual codimension-two classification ([Garber–Gavrilyuk–Magazinov, Definition 1.2](https://arxiv.org/pdf/1212.1019#page=2)). In particular, generic metric forms on a fixed lattice give this class: their Delone subdivisions are triangulations ([Dutour Sikirić–Schürmann–Vallentin, §2](https://arxiv.org/pdf/math/0601084#page=4)), and the Voronoi ridge dual to a Delone triangle is incident with its three vertex cells. Finite products of the covered factors also have the spectral product-factor implication by successive application of the theorem, whether or not the larger product itself has weak-tiling uniqueness. Invertible affine changes of the first factor preserve this implication by the inverse-transpose change of frequencies.