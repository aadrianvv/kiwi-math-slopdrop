# Feldman's counting-measure converse fails even for the disk

There is a holomorphic surjection \(\psi:\mathbb D\to\mathbb D\) extending \(1/2\)-Hölder continuously to \(\overline{\mathbb D}\), for which the inclusion \(H^2(\mathbb D)\to L^2(n_\psi\,dA)\) is **compact**, but \(\psi'\) is not a multiplier \(H^2(\mathbb D)\to A^2(\mathbb D)\). Here \(n_\psi(w)\) is the number of preimages in the open disk, counted with multiplicity. The construction also works with a round annulus as image, using its Hardy space defined by positive harmonic majorants.

This answers [Nathan S. Feldman, *Pointwise multipliers from the Hardy space to the Bergman space*, Illinois J. Math. **43** (1999), 211–220, Question 3 on p. 220 (author PDF p. 8)](https://feldman.academic.wlu.edu/files/pdffiles/Multipliers.pdf#page=8). Feldman's Theorems 2.3 and 2.7 are complementary: essentially bounded valence makes \(1/2\)-Hölder continuity sufficient, and the multiplier assumption implies the counting-measure inclusion. We allow unbounded counting multiplicity over an interior compact set, but it is uniformly bounded near the image boundary. Searches for the exact question, its counting-function formulation, and follow-up Hardy/Bergman multiplier papers did not find this converse counterexample; the Besov-to-Besov/univalent multiplier problem in [*Besov spaces, multipliers and univalent functions*](https://doi.org/10.1007/s11785-011-0160-3) is different. Questions 1 and 2 of Feldman concern the image region rather than the behavior of a given parametrization; they are not addressed here.

## 1. One real boundary function

In any prescribed open arc \(J\subset\partial\mathbb D\), choose pairwise disjoint intervals \(a_j+\ell_j(-1,2)\) in angular coordinates, converging to a fixed \(t_*\) in \(J\), with \(0<\ell_j<1/10\) and \(\sum_j \ell_j(j+1)<\infty\). The union and its only accumulation point can be confined to a compact subarc of \(J\). Let \(\chi\in C^\infty_c(-1,2)\) equal 1 on \([0,1]\). Put
\[
 v_j(x)=\chi(x)\sum_{k=1}^{j}2^{-k/2}\sin(2\pi 2^k x),\qquad
 h(a_j+\ell_j x)=\sqrt{\ell_j}\,v_j(x)\quad(-1<x<2),
\]
and let \(h=0\) elsewhere on the circle. The \(v_j\) are uniformly \(C^{1/2}\): for a displacement \(d\) one uses \(\min(2,2\pi 2^k|d|)\) in the sine sum and splits at \(2^k\asymp |d|^{-1}\). Multiplying by the fixed \(\chi\) preserves the bound. Scaling as above preserves the Hölder seminorm. Between distinct supports, each value is bounded by a constant times the square root of its distance to the intervening interval endpoint, giving the same global Hölder bound.

Use the squared \(H^{1/2}\) seminorm \(\iint |h(t)-h(s)|^2/|e^{it}-e^{is}|^2\,dt\,ds\). Each packet has squared seminorm \(O(\ell_j(j+1))\). Indeed, on the real line
\(\|v_j(\cdot+d)-v_j\|_2^2\le C\min(1,|d|,2^j d^2)\) by fixed support, the uniform Hölder estimate, and \(\|v_j'\|_\infty\le C2^{j/2}\). Integrate against \(dd/d^2\) from zero to infinity, and rescale; embedding the packets into a fixed angular chart costs only a universal comparison and an \(O(\|h_j\|_2^2)\) term for separated angles. For distinct packet supports the squared difference is at most twice the sum of the separate squared differences. Thus \(h\in H^{1/2}(\partial\mathbb D)\).

Conversely, for the core \(I_j=a_j+\ell_j[0,1]\),
\[
 \int_{I_j}\!\!\int_{I_j}\frac{|h(t)-h(s)|^2}{|t-s|^2}\,dt\,ds
 \ \ge\ c\ell_j j-C\ell_j .                                           \tag{1}
\]
On the unit interval the sine sum's periodic \(H^{1/2}\) seminorm is a fixed positive multiple of \(\sum_{k\le j} 2^k(2^{-k/2})^2=j\), by Fourier orthogonality and the periodic difference kernel \(\sum_{n\in\mathbb Z}(x-y+n)^{-2}\). The difference between the straight and periodic seminorms is bounded above by a universal constant: the only singular extra part is the wrap from one endpoint to the other. If the distances to the two endpoints are \(x,y\) with \(x+y<1/2\), the squared difference is at most \(C(x+y)\), using the zero endpoint values and the uniform Hölder bound. The wrap contribution is then at most \(C\int_{[0,1/2]^2}(x+y)^{-1}dxdy<\infty\). Rescaling yields (1).

Let \(H\) be the analytic Schwarz integral of \(h\), with \(\Re H=P[h]\). Its harmonic conjugate on the boundary is the circular Hilbert transform, which is bounded on \(C^\alpha\) for \(0<\alpha<1\), and the Poisson extension of \(C^\alpha\) data is \(C^\alpha\) on the closed disk. These classical estimates also follow by subtracting the value at the kernel singularity and splitting at the comparison displacement (the far kernel difference is \(O(d/t^2)\)). Consequently \(H\) is \(1/2\)-Hölder on the closed disk. Its Dirichlet integral is finite: in the Taylor expansion the positive Fourier coefficients of \(h\) are doubled, and \(\int_{\mathbb D}|H'|^2dA\) is a constant multiple of their sum weighted by the index. Also \(H\) is holomorphic across every closed subarc separated from \(\operatorname{supp}h\), directly from the Schwarz integral kernel.

The local trace inequality in the angular-logarithmic rectangle \(I_j\times(0,\ell_j)\) gives
\[
 \int_{I_j^2}\frac{|h(t)-h(s)|^2}{|t-s|^2}\,dt\,ds
 \ \le\ C\int_{T_j}|H'(z)|^2\,dA(z),\qquad
 T_j=\{e^{-y+it}:t\in I_j,\ 0<y<\ell_j\}.                             \tag{2}
\]
Here is a scale-free verification. On the scaled unit square subtract the mean of \(u=\Re H\); reflection across its vertical and top faces followed by a fixed cutoff gives an extension to the upper half-plane with gradient energy at most \(C\int|\nabla u|^2\), by the square Poincaré inequality. With \(V(\xi,y)\) its horizontal Fourier transform, integrating the derivative of \(|V|^2\) gives
\[
 |\xi|\,|V(\xi,0)|^2
 \le\int_0^\infty (|\partial_y V|^2+\xi^2|V|^2)\,dy.
\]
Integration in \(\xi\) controls the usual \(H^{1/2}\) boundary difference seminorm, and restricting the double integral to the original interval only reduces it. Both quantities have the same scaling in dimension two. The angular-logarithmic chart preserves two-dimensional Dirichlet energy, and \(|\nabla\Re H|=|H'|\). This proves (2). Equations (1)–(2) show that
\[
 \ell_j^{-1}\int_{T_j}|H'|^2\,dA\longrightarrow\infty.                 \tag{3}
\]
These sets lie in Carleson boxes of size \(O(\ell_j)\) in Feldman's Theorem 1.3.

## 2. Onto the annulus with tame valence near the boundary

Take a Riemann map \(F_0\) of \(\mathbb D\) onto the rectangle
\[
 \{x+iy:0<x<1,\ -4\pi<y<4\pi\}.
\]
It extends homeomorphically to the boundary, analytically across open side arcs by reflection, and in a local square-root coordinate across each corner. Indeed \((F_0-F_0(\zeta))^2\) takes a corner half-neighborhood on the domain side to a half-plane neighborhood and reflects with nonzero derivative at \(\zeta\). The nonzero derivative follows also by reflecting the inverse in the straightened coordinate. Thus locally at a corner \(F_0=F_0(\zeta)+S q(S)\) where \(S=(z-\zeta)^{1/2}\) on the domain and \(q\) is holomorphic with \(q(0)\ne0\). In particular the extension is \(1/2\)-Hölder on the closed disk. Its Dirichlet area equals the rectangle area by univalence.

Place \(J\) above in the preimage of an open horizontal side subarc strictly between \(\Re F_0=1/4\) and \(1/3\). Set \(F=F_0+\epsilon H\) and \(\phi=e^F\), where \(0<\epsilon\|H\|_\infty<1/100\). The real trace of \(H\) is zero on all vertical-side arcs; it is also zero outside the horizontal support patch. There, and by the strict margin on the patch, \(0\le\Re F\le1\) on the boundary and \(0<\Re F<1\) in the disk. For every \(w\) with \(0<\Re w<1\) and \(|\Im w|<2\pi\), the boundary homotopy \(F_0+t\epsilon H\) avoids \(w\): on the vertical sides the real coordinates are still exactly 0 or 1, and on the horizontal sides the imaginary coordinates remain outside \([-2\pi,2\pi]\). Its winding is 1. By uniform continuity one may apply the argument principle on radii tending to one, so \(w\in F(\mathbb D)\). A logarithm of any \(1<|v|<e\) has a representative with imaginary part in \([-\pi,\pi]\). Hence \(\phi(\mathbb D)\) is exactly
\(A=\{1<|v|<e\}\).

The map \(\phi\) is \(1/2\)-Hölder, and \(\int |\phi'|^2dA<\infty\) because \(|e^F|\le e\) and \(F_0,H\) have finite Dirichlet area. On the boxes \(T_j\) the derivative \(F_0'\) is uniformly bounded, since the boxes accumulate only on the interior of a horizontal side arc. The triangle inequality in \(L^2(T_j)\), (3), and \(|e^F|\ge1\) therefore give
\[
 \ell_j^{-1}\int_{T_j}|\phi'|^2dA\longrightarrow\infty.                 \tag{4}
\]
In particular \(\phi'\) is not a multiplier.

The set on the closed disk where \(\Re F\in\{0,1\}\) is exactly the union of the two closed vertical-side preimage arcs. At a noncorner point of either arc, \(\phi\) is holomorphic across it and nonconstant, hence it has a neighborhood of finite local valence. At a corner, \(H\) is holomorphic in \(z\) across it; in the \(S\) coordinate just described, \(F\) has nonzero derivative at \(S=0\), as the perturbation contributes only a constant and \(O(S^2)\). Thus \(\phi\) has a locally injective chart there on the disk side. A finite cover of these compact arcs bounds all their local multiplicities by a fixed total. On the compact complement of this cover in the closed disk, the continuous real part stays a positive distance from \(\{0,1\}\). It follows that \(n_\phi\) is uniformly bounded on sufficiently thin collars of both circles of \(A\). Also \(\int_A n_\phi\,dA=\int_{\mathbb D}|\phi'|^2dA<\infty\) by holomorphic area change of variables.

For completeness this gives a compact embedding for the counting measure. If \(u\) is positive harmonic on \(A\), its circular mean is affine in \(\log r\) for \(1<r<e\), hence at most twice its mean at \(r=\sqrt e\). The latter is bounded by a fixed constant times \(u\) at any fixed basepoint, by Harnack on that compact circle. Applying this to the harmonic majorants of \(|f|^2\), the squared \(L^2(n_\phi dA)\) norms on the two collars of width \(\delta\) are \(O(\delta\|f\|_{H^2(A)}^2)\). On the intervening compact set the measure is finite and a bounded weakly null Hardy sequence tends uniformly to zero (bounded evaluations, Harnack, and normality). This proves compactness.

## 3. The disk image

Use the proper map \(J_0(v)=v+e/v\) from \(A\) onto the open ellipse with semiaxes \(e+1,e-1\). On each boundary circle its image is that ellipse boundary. On each intermediate circle \(|v|=r\) its image lies on the confocal ellipse with semiaxes \(r+e/r,|r-e/r|\), strictly inside the outer ellipse, with the middle circle giving a segment. Conversely the two roots of \(v^2-wv+e=0\) are in \(A\) at \(w=0\) and cannot leave \(A\) as \(w\) ranges over the open connected ellipse, since no root on either boundary circle can map into its interior. This proves surjectivity and properness, with degree two including multiplicity. Let \(R\) conformally map the ellipse onto \(\mathbb D\); by analytic boundary reflection \(R\) and its derivative extend continuously to the closure with bounded derivative. Put \(\psi=R\circ J_0\circ\phi\). This map is onto the disk and \(1/2\)-Hölder. Both outer derivatives are bounded on the relevant closures, so \(\int_\mathbb D |\psi'|^2\,dA<\infty\).

On \(T_j\), for all large \(j\), \(\Re F<2/5\) by the placement of the support patch, so the values of \(\phi\) on those boxes remain separated from the critical points of \(J_0\), of modulus \(\sqrt e\), and in a compact subset of \(A\) by the lower margin \(\Re F>1/5\) there. Thus both outer derivatives have uniform positive lower bounds on the relevant images. Equation (4) equally holds with \(\psi'\), proving nonmultiplication. Finally properness of \(J_0\) and boundary continuity of \(R^{-1}\) imply that the preimages in \(A\) of all sufficiently near-boundary disk values lie in the two good collars. The counting rule for compositions, with multiplicities, now gives \(n_\psi\le 2\,\sup n_\phi\) on a disk boundary collar. The rest of \(n_\psi dA\) is a finite compactly supported measure. As above, the radial \(H^2(\mathbb D)\) mean bound and normality give compactness of the counting-measure inclusion. This proves the claimed counterexample with the disk as image.
