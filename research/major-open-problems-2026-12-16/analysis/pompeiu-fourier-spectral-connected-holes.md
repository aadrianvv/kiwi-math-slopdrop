# The Pompeiu property for connected Fourier-spectral open sets, including holes

Research addendum to *Bounded Fourier-spectral domains have the Schiffer property*. Independent proof audit passed; final priority checking remains separate. The essentially-filled measurable hypothesis is substantive; arbitrary measurable spectral sets are not covered.

**Theorem.** Let \(d\ge 2\) and let \(A\subset\mathbb R^d\) be a bounded Lebesgue measurable set of positive measure for which the exponential functions at a set of real frequencies form an orthogonal basis of \(L^2(A)\). Put \(K=\operatorname{supp}(\mathbf 1_A\,dx)\) and let \(E_\infty\) be the unbounded component of \(\mathbb R^d\setminus K\). Suppose either

1. \(A\) is open and connected, with no restriction on its boundary or bounded exterior components; or
2. \(A\) agrees almost everywhere with the filled support \(L=\mathbb R^d\setminus E_\infty\).

Then \(A\) has the Pompeiu property, even with only orientation-preserving rigid motions. Equivalently here, its indicator Fourier–Laplace transform vanishes identically on no centered complex sphere of nonzero complex radius. In particular (2) applies to any \(A\) agreeing with a compact set with connected complement of its essential support. Neither boundary regularity nor (2) is required in (1).

The reason holes can be allowed in (1) is that the local kernel of the spectral projector can evaluate the compactly supported Helmholtz solution on \(A\) without supposing that the solution vanishes in the holes.

## 1. Compact Helmholtz potential

Use \(\widehat f(z)=\int e^{-2\pi i x\cdot z} f(x)\,dx\), with the bilinear \(z\cdot z=\sum_j z_j^2\). The classical Fourier criterion of [Brown–Schreiber–Taylor, *Spectral synthesis and the Pompeiu problem*](https://www.numdam.org/article/AIF_1973__23_3_125_0.pdf), Theorem 4.1 and the higher-dimensional remark after Theorem 3.1, applies to the compactly supported measure \(\chi\,dx\), \(\chi=\mathbf 1_A\); see also [Williams 1976](https://doi.org/10.1007/BF01360881) and [Kolountzakis–Spyridakis 2024, §1](https://arxiv.org/abs/2404.03405). In the direction needed, failure of orientation-preserving Pompeiu implies \(\widehat\chi(z)=0\) on \(z\cdot z=\lambda/(4\pi^2)\) for some \(\lambda\in\mathbb C\setminus\{0\}\). The parameter zero is excluded by \(\widehat\chi(0)=|A|>0\). Conversely, a full sphere of zeros supplies a nonzero complex exponential annihilating the rigid-motion integrals. We will not assume the radius or parameter is real.

For such a shell, the function
\[
   G(z)=\frac{\widehat\chi(z)}{\lambda-4\pi^2 z\cdot z}
\]
extends holomorphically across the shell because it is a smooth complex hypersurface and the numerator vanishes there. For completeness, the quotient obeys the Paley–Wiener–Schwartz bound directly. Choose \(R\) with \(K\subset\overline{B(0,R)}\). For any \(z\), the two complex roots in \(w\) of \(\lambda-4\pi^2(z+w e_1)\cdot(z+w e_1)\) are counted with multiplicity. There is a radius \(r\in[1,4]\) staying at least \(1/4\) away from both root moduli; on \(|w|=r\), the polynomial modulus is then at least \(4\pi^2/16\). The numerator there has modulus at most \(|A|e^{2\pi R(|\operatorname{Im}z|+4)}\). Cauchy's bound on the \(w\)-disc gives \(|G(z)|\le C e^{2\pi R|\operatorname{Im}z|}\), uniformly in \(z\). Paley–Wiener–Schwartz therefore supplies a compactly supported distribution \(V\) with \(\widehat V=G\), so
\[
      (\Delta+\lambda)V=\chi,\qquad
      \widehat V(0)=|A|/\lambda.                                  \tag{1}
\]
For real \(\lambda\) take the real part of \(V\) if necessary; it still has compact support and satisfies (1).

In fact \(V\in C^1(\mathbb R^d)\). Standard local \(W^{2,p}\) elliptic regularity holds here for every finite \(p\): alternatively solve locally for the bounded right-hand side on a sufficiently small ball with zero Dirichlet condition (the small ball avoids any positive real Dirichlet resonance), and subtract the local \(W^{2,p}\) solution; the homogeneous distributional remainder is smooth. Sobolev embedding with \(p>d\) gives the assertion. On the connected open \(E_\infty\), \(V\) is a real-analytic solution of the homogeneous constant-coefficient equation (complex values allowed) and is zero near infinity because it has compact support, so \(V=0\) throughout \(E_\infty\). Thus \(\operatorname{supp}V\subset L\), and continuity gives \(V=\nabla V=0\) on \(\partial E_\infty\). Since \(K\) is compact, the complement has a unique unbounded component when \(d\ge2\); its boundary is contained in \(K\).

## 2. Exactly where the spectral kernel can evaluate \(V\)

Let \(\Lambda\) be a Fourier spectrum of \(A\), normalized so that \(|A|^{-1/2}e_\ell\) is an orthonormal basis, where \(e_\ell(x)=e^{2\pi i\ell\cdot x}\). The spectrum is uniformly separated since the difference of distinct frequencies is a zero of the continuous \(\widehat\chi\), which is nonzero near zero. For any \(\gamma\in\Lambda\), the translate \(\Gamma=\Lambda-\gamma\) is again a spectrum (modulation of functions on \(A\)) and contains 0. For every other \(\xi\in\Gamma\), orthogonality to the constant gives \(\widehat\chi(\xi)=0\). By (1),
\[
  \widehat V(\xi)=0\quad
  \text{unless }\xi=0\text{ or }4\pi^2|\xi|^2=\lambda.               \tag{2}
\]
Uniform separation makes this an at most finite set of possible nonzero sampled values.

Assume first that \(A=\Omega\) is open and connected. Then \(K=\overline\Omega\). The geometric claim is
\[
                      \Omega-L\subset\Omega-\Omega.              \tag{3}
\]
If \(x\in\Omega\) and \(y\in\overline\Omega\), take \(y'\in\Omega\) near \(y\) so \(x+y'-y\in\Omega\), proving \(x-y\in\Omega-\Omega\). For \(y\) in a bounded component \(J\) of \(\mathbb R^d\setminus\overline\Omega\), suppose \(t=x-y\notin\Omega-\Omega\). Then \(\Omega\) and \(\Omega+t\) are disjoint open sets, so \(\Omega\) is disjoint even from \(\overline\Omega+t\). The connected set \(\Omega\) meets \(J+t\) at \(x\), hence \(\Omega\subset J+t\). Every such \(J\) is contained in \(\operatorname{conv}\overline\Omega\), because a point outside that convex hull has a ray to infinity in a separating open half-space. Taking suprema of linear functionals \(u\cdot x\) in \(\Omega\subset J+t\) yields \(h_\Omega(u)\le h_J(u)+u\cdot t\le h_\Omega(u)+u\cdot t\), for every \(u\in\mathbb R^d\). Thus \(t=0\), inconsistent with \(y\notin\Omega\). This proves (3).

Define the tempered distribution \(P_\Gamma=\sum_{\xi\in\Gamma} e_\xi\) (uniform separation bounds the number of terms in balls). Completeness of the ONB means that as a distribution on \(\Omega\times\Omega\),
\[
                  P_\Gamma(x-y)=|\Omega|\delta(x-y).
\]
Indeed, pairing against a smooth compactly supported product test of \(x,y\) is the polarized Parseval identity, and finite sums of product tests are dense in the smooth compactly supported test space. To infer
\[
           P_\Gamma=|\Omega|\delta_0\quad\text{on }\Omega-\Omega,   \tag{4}
\]
fix \(x_0,y_0\in\Omega\). For \(h\) supported sufficiently near \(x_0-y_0\) and \(\eta\) supported near \(y_0\) of integral one, the test \(h(x-y)\eta(y)\) is supported in \(\Omega\times\Omega\); the difference coordinates \((x-y,y)\) identify its pairing with the pairing of the one-variable difference distribution against \(h\). This works locally at every point of \(\Omega-\Omega\).

For every \(\phi\in C_c^\infty(\Omega)\), the convolution test \(\check V*\phi\), with \(\check V(x)=V(-x)\), is smooth and compactly supported in \(\operatorname{supp}\phi-\operatorname{supp}V\subset\Omega-L\). Hence (3) and (4) give \(P_\Gamma*V=|\Omega|V\) on \(\Omega\) (no need for \(V\) to vanish in any hole). On all of \(\mathbb R^d\) the Fourier transform of this convolution is \(\widehat V\,\sum_{\xi\in\Gamma}\delta_\xi\), which is supported on the finite set in (2). Therefore \(V|_\Omega\) is the restriction of the finite wave function
\[
       g_\Gamma(x)=\lambda^{-1}
          +\frac{1}{|\Omega|}
             \sum_{\substack{\xi\in\Gamma\setminus\{0\}\\
                            4\pi^2|\xi|^2=\lambda}}
                  \widehat V(\xi)e_\xi(x).                         \tag{5}
\]

In case (2) of the theorem no open set or projector kernel is needed. The identity \(V=0\) outside \(L\) gives \(V=\chi V\) a.e. since \(A=L\) a.e. Thus the spectrum coefficients of \(V|_A\) are exactly the global \(\widehat V(\xi)\), up to the factor \(1/|A|\) in expansion in the unnormalized \(e_\xi\). By (2) the ONB expansion yields (5) with \(|A|\) replacing \(|\Omega|\), now as a.e. equality on \(A\).

## 3. Periods and the boundary of the unbounded component

In either case the same finite exponential sum \(g=g_\Gamma\) results for every translated spectrum. Indeed, the difference of any two proposed sums vanishes on a set of positive measure. Choose a line direction separating the scalar products of their finitely many distinct frequencies. By Fubini there is a parallel line on which the difference vanishes on a set of positive one-dimensional measure. By one-variable analyticity it vanishes on that line, and Vandermonde independence there gives zero for every coefficient.

We also have \(V=g\), \(\nabla V=\nabla g\) on \(K\). For open \(\Omega\) this follows by continuity from equality on \(\Omega\). In the measurable case, equality holds on the density-one points of the full-measure equality subset of \(A\), by continuity. At any such point the derivative of the \(C^1\) difference is zero: a nonzero derivative would by differentiability leave a whole fixed-aperture cone of nonzero difference, contrary to density one. These points are dense in \(K=\operatorname{supp}(\chi\,dx)\), again giving the equality of values and gradients. Consequently
\[
      \partial E_\infty\subset S=\{x:g(x)=0,\ \nabla g(x)=0\}.     \tag{6}
\]
If there is no nonconstant real frequency in (5), \(g=\lambda^{-1}\ne0\), already impossible on the nonempty \(\partial E_\infty\). This excludes all negative real and nonreal \(\lambda\) and any empty shell support, without an extra positivity premise. For \(\lambda>0\), \(V\) is real as chosen in §1, so uniqueness by positive-measure agreement gives real \(g\) and a symmetric nonempty nonconstant frequency support \(D=-D\).

Since \(D\subset\Lambda-\gamma\) for each \(\gamma\in\Lambda\), every frequency \(h\in D\) is a period of \(\Lambda\): \(\Lambda+h\subset\Lambda\) and the opposite inclusion follows by \(-h\in D\). The additive subgroup \(H=\mathbb ZD\) is discrete, as some translate is contained in the uniformly separated \(\Lambda\). It has full real span. Otherwise take a nonzero direction perpendicular to \(H\), along which \(g\) is constant. For every \(x\in K\), the last point of \(K\) on the ray from \(x\) in that direction is in \(\partial E_\infty\): the remaining ray lies in the unbounded complementary component. So (6) would give \(g=0\) throughout \(K\); positive-measure uniqueness contradicts the nonzero constant coefficient in (5).

## 4. The incompatible squarefree critical separator

Take a full basis \(h_1,\dots,h_d\) of \(H\) and let \(z_j=e^{2\pi i h_j\cdot x}\). Then \(g(x)=F(z)\) for a Laurent polynomial \(F\), whose nonconstant exponents lie on a strictly convex ellipsoid in these coordinates. Their convex hull contains \(0\) in its interior, by symmetry and full span. In particular each proper exposed Newton edge of \(F\) contains exactly its two endpoint terms, and this binomial is squarefree: divide by a Laurent monomial and use an integral unimodular exponent change carrying the primitive edge direction to the first coordinate, leaving a nonzero multiple of \(z_1^m-\alpha\) for \(m\ge1\), \(\alpha\ne0\).

The whole \(F\) is squarefree. If \(F=Q^2R\) for a nonunit \(Q\), choose an edge of \(\operatorname{Newt}(Q)\) and a nonzero direction in the relative interior of its \((d-1)\)-dimensional normal cone (the whole segment counts as the edge if the Newton polytope is a segment). Avoid faces of \(\operatorname{Newt}(R)\) of dimension at least two, whose normal cones have dimension at most \(d-2\), and directions orthogonal to any nonparallel edge of \(\operatorname{Newt}(R)\). These exclusions have codimension at least one within that cone. The Minkowski-sum and face-product rules then exhibit a proper edge binomial of \(F\) divisible by a square of the nonmonomial edge factor of \(Q\), a contradiction.

For a squarefree Laurent polynomial, \(F=\partial_1F=\cdots=\partial_d F=0\) has complex codimension at least two in the complex torus. Indeed, intersections of different irreducible hypersurfaces have codimension at least two, and on any one irreducible hypersurface the singular locus is proper in characteristic zero (a suitable nonzero derivative is not divisible by the irreducible factor, after clearing unit monomials). Exponential coordinates are locally biholomorphic in the complexified \(x\)-coordinates, so \(g=\nabla g=0\) has the same local complex codimension bound.

We need the real consequence that \(S\) does not separate \(\mathbb R^d\). One direct justification avoids any assumptions on \(\partial E_\infty\). From (5), \(\Delta g=-\lambda(g-1/\lambda)\), so at a point of \(S\), \(\Delta g=1\) and at least one diagonal Hessian entry \(\partial_{jj}g\) is nonzero. Near that point, \(\partial_jg=0\) is a regular real-analytic graph, with holomorphic complexification. On a small connected real graph chart at least one of \(g,\partial_1 g,\dots,\partial_d g\) restricts to a non-identically-zero real-analytic function; otherwise, by the holomorphic identity theorem in graph coordinates, their common complex zero set would contain the complex graph, contrary to codimension at least two. The zero set of this nontrivial real-analytic function in the chart is contained in a countable union of regular hypersurface patches of the chart. To see the countable covering, at each zero select a nonzero derivative of least order; its immediate parent derivative vanishes at the point and has a nonzero partial derivative, so the point lies in the regular part of that derivative's zero set. Thus \(S\) is contained in countably many smooth patches of real dimension at most \(d-2\).

For any \(x,y\notin S\), choose \(z\) outside the two cones \(\{x+t(s-x):s\in S,\ t\ge1\}\) and \(\{y+t(s-y):s\in S,\ t\ge1\}\). Each cone has zero \(d\)-dimensional measure by countably many locally Lipschitz parametrizations of dimension at most \(d-1\); one may split the charts and the \(t\)-variable into countably many bounded pieces. The two line segments \(xz,zy\) avoid \(S\), proving \(\mathbb R^d\setminus S\) path connected. But \(E_\infty\setminus S\) is nonempty (since \(S\) is null), relatively open, and relatively closed in \(\mathbb R^d\setminus S\) by (6); there is a point in \(K\setminus S\) of its complement since \(|K|>0\). This contradicts connectedness and finishes the proof.

## 5. Scope and prior

The classical argument from Pompeiu failure to a compact Helmholtz potential is not new; the division estimate above is included to fix the exact normalization and allow all complex parameters. The new connection proposed here is (3)–(5) and the periodic squarefree obstruction thereafter (the latter shared with the Schiffer companion). No Pompeiu-to-Schiffer equivalence for holes is used or claimed. Compact support in \(L\) alone does not justify replacing the global Fourier samples of \(V\) by integrals over \(A\): (3)–(4) are what make open connected sets with holes possible. For an arbitrary disconnected measurable set the needed geometric or analytic replacement is not established.

The work concerns Fourier spectrality in Fuglede's sense, not spectral synthesis, the existence of a single Laplacian eigenvalue, or the discrete Fuglede–Pompeiu question. The polytopal Pompeiu theorem of Williams and Kolountzakis–Spyridakis already covers all convex Fourier-spectral bodies, since [Lev–Matolcsi](https://arxiv.org/abs/1904.12262) show they are polytopes. The known polytopal theorem also covers finite polytopal unions regardless of spectrality. Targeted searches did not locate the connected nonconvex Fourier-spectral or measure-saturated scope; novelty remains provisional.


**Unrestricted rigidity is a different question.** [Colbrook–Stepaniants, arXiv:2608.01579](https://arxiv.org/abs/2608.01579) report analytic planar counterexamples to unrestricted Schiffer and Pompeiu rigidity; [Guo, arXiv:2609.35419v3](https://arxiv.org/abs/2609.35419v3) reports convex counterexamples in dimensions 2–18, 20 and 21. Their statements are not restricted to Fourier-spectral domains. The theorem here establishes the positive result under Fourier spectrality; it is not presented as progress toward unrestricted rigidity.
