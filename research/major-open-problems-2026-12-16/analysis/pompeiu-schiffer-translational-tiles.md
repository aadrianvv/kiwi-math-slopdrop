# Variational Schiffer and Pompeiu properties of translational tiles

*Research draft, 17 December 2026. The theorem concerns actual single translational tilings, with no periodicity, spectrality, convexity, or boundary regularity hypothesis.*

**Theorem.** Let \(A\subset\mathbb R^d\), \(d\ge2\), be bounded and Lebesgue measurable of positive measure. Suppose it tiles by translations, i.e. \(\sum_{t\in T}\mathbf1_A(x-t)=1\) almost everywhere for a discrete translation set \(T\).

1. If \(A=\Omega\) is open, it has the variational Schiffer property: there do not exist \(\lambda>0\), \(u\in H^1(\Omega)\setminus\{0\}\), and a scalar \(c\) such that \(u-c\in H_0^1(\Omega)\) and
   \[
    \int_\Omega \nabla u\cdot\nabla\overline\varphi=\lambda\int_\Omega u\overline\varphi
      \qquad(\varphi\in H^1(\Omega)).
   \]
   No connectedness or absence of holes is assumed in this statement.
2. Set \(K=\operatorname{supp}(\mathbf1_A\,dx)\), let \(E_\infty\) be the unbounded component of \(\mathbb R^d\setminus K\), and let \(L=\mathbb R^d\setminus E_\infty\) be the filled support. If \(A\) is open and connected, or if \(A=L\) almost everywhere, then \(A\) has the Pompeiu property for orientation-preserving rigid motions. Thus no nonzero complex-radius centered sphere is contained in the Fourier–Laplace zero set of \(\mathbf1_A\).

The basic mechanism is that a compact-support Helmholtz potential copied across the tiles analytically acquires **periods**, even if the tiling itself has none.

## 1. Compact-source formulation

We use the Fourier convention \(\widehat f(z)=\int e^{-2\pi ix\cdot z} f(x)\,dx\), and the complex bilinear square \(z\cdot z=\sum_i z_i^2\). Write \(\chi=\mathbf1_A\). In both cases we seek to rule out
\[
                 (\Delta+\lambda)V=\chi                              \tag{1}
\]
for an appropriate compactly supported distribution \(V\), where \(\lambda\ne0\).

In case 1, if \(c=0\), extend \(u\) by zero using \(u\in H_0^1(\Omega)\). By the weak equation tested on restrictions of global smooth tests, the extension solves the homogeneous equation on \(\mathbb R^d\). Its Fourier transform vanishes away from the real sphere \(4\pi^2|\xi|^2=\lambda\); since the extension has compact support the transform is continuous, so it vanishes everywhere. This contradicts \(u\ne0\). Otherwise let \(V\) be the zero extension of \((c-u)/(\lambda c)\), in \(H^1(\mathbb R^d)\). The same test calculation gives (1), and \(V=0\) almost everywhere outside \(A\). The real part may be taken, preserving the same equation and support.

In case 2 we use the classical Fourier criterion of [Brown–Schreiber–Taylor, *Spectral synthesis and the Pompeiu problem*](https://www.numdam.org/article/AIF_1973__23_3_125_0.pdf), Theorem 4.1 and the higher-dimensional remark after Theorem 3.1. Failure of the orientation-preserving Pompeiu property gives a nonzero complex \(\lambda\) for which \(\widehat\chi(z)\) vanishes on \(4\pi^2 z\cdot z=\lambda\). The zero parameter is excluded by \(\widehat\chi(0)=|A|>0\). The entire quotient \(\widehat V(z)=\widehat\chi(z)/(\lambda-4\pi^2z\cdot z)\) extends across this smooth hypersurface. To see it has a Paley–Wiener–Schwartz bound, take \(K\subset B(0,R)\); for each \(z\), choose a radius \(r\in[1,4]\) a distance at least \(1/4\) from the moduli of both roots, counted with multiplicity, of the denominator on the line \(z+w e_1\). On \(|w|=r\), the denominator has modulus at least \(4\pi^2/16\), while the numerator has modulus at most \(|A|\exp(2\pi R(|\operatorname{Im}z|+4))\). Cauchy's estimate at \(w=0\) gives the required uniform exponential-type bound. Thus \(V\) is the Fourier transform inverse of that quotient as a compactly supported distribution and solves (1).

For either case, \(V\in C^1(\mathbb R^d)\): bounded right-hand side in (1) gives local \(W^{2,q}\) elliptic regularity for all finite \(q\), followed by Sobolev embedding. For example one may solve in each sufficiently small ball with bounded right hand side and with zero Dirichlet condition, using the ordinary Laplacian estimate and the small-ball invertibility of \(\Delta+\lambda\); the distributional homogeneous remainder is smooth. On \(E_\infty\) the potential is analytic and zero near infinity by compact support. Unique continuation gives \(V=0\) on all \(E_\infty\). Hence \(\operatorname{supp}V\subset L\) and \(V=\nabla V=0\) on \(\partial E_\infty\). For real \(\lambda\) we can again take the real part without affecting those properties or (1). In particular, under the filled-support alternative \(V=0\) almost everywhere outside \(A\).

## 2. Analytic gluing on translates

The translation set \(T\) is uniformly separated, since \(|A\cap(A+x)|\) is continuous in \(x\) and positive in a neighborhood of \(0\), whereas distinct tiles overlap only in a null set. In particular the sum
\[
                  g(x)=\sum_{t\in T} V(x-t)
\]
is locally finite by compact support. The tiling identity and (1) give \((\Delta+\lambda)g=1\) globally, so \(g\) is real analytic (complex-valued if necessary). We claim that for **every** \(t\in T\), \(g(x+t)=V(x)\) almost everywhere on \(A\).

If \(V=0\) almost everywhere outside \(A\), this is immediate from the almost-everywhere disjoint tiling and the countability of \(T\). This covers case 1 and the filled-support alternative of case 2. For the open connected alternative of case 2, we use
\[
                     \Omega-L\subset\Omega-\Omega.                   \tag{2}
\]
Indeed \(K=\overline\Omega\). For \(x\in\Omega,y\in K\), approximate \(y\) by \(y'\in\Omega\) close enough that \(x+y'-y\in\Omega\). This gives \(x-y\in\Omega-\Omega\). If \(y\) belongs to a bounded component \(J\) of \(\mathbb R^d\setminus K\) and \(s=x-y\notin\Omega-\Omega\), then \(\Omega\) is disjoint from \(\Omega+s\) and hence, by openness, from \(K+s\). As it meets \(J+s\) at \(x\) and is connected, \(\Omega\subset J+s\). Every bounded component \(J\) of the complement lies in \(\operatorname{conv}K\), since a point outside this convex hull has a ray to infinity in a separating open half space. Taking support suprema now gives
\[
       h_\Omega(v)\le h_J(v)+v\cdot s\le h_\Omega(v)+v\cdot s
       \qquad(v\in\mathbb R^d).
\]
This implies \(s=0\), inconsistent with \(x\in\Omega,y\in J\). This proves (2). Distinct translates of \(\Omega\) are disjoint open sets, so distinct \(t,t'\in T\) satisfy \(t'-t\notin\Omega-\Omega\). By (2) and \(\operatorname{supp}V\subset L\), for \(x\in\Omega\) we have \(V(x+t-t')=0\). Thus the claim holds even pointwise on this \(\Omega\).

For \(t,t'\in T\), the analytic function \(g(x+t)-g(x+t')\) consequently vanishes on a set of positive measure, and hence vanishes identically (apply the standard real-analytic zero-set property to the real and imaginary parts). Thus all \(t-t'\) are periods of \(g\). Those differences span \(\mathbb R^d\): otherwise all translations lie in a single affine hyperplane and the bounded tiles lie in a fixed slab, contradicting the a.e. covering. Choose a fixed \(t_0\) and \(d\) independent periods from \(T-t_0\). Their integer span \(\Gamma\) is a discrete full-rank period lattice without any assumption that the tiling itself is periodic. For convenience translate \(g\) by \(t_0\), keeping its name, so that \(g=V\) almost everywhere on \(A\). On the torus of \(\Gamma\), its Fourier coefficients solve
\[
       (\lambda-4\pi^2|\xi|^2)\widehat g_\Gamma(\xi)=\mathbf1_{\{\xi=0\}}
       \qquad(\xi\in\Gamma^*).
\]
Since the reciprocal lattice \(\Gamma^*\) is discrete, the analytic \(g\) is a trigonometric polynomial, with constant coefficient \(1/\lambda\) and all nonconstant frequencies lying on a single finite shell at \(4\pi^2|\xi|^2=\lambda\).

## 3. The critical separator obstruction

The equality \(g=V\) almost everywhere on \(A\) gives \(g=V\) and \(\nabla g=\nabla V\) on \(K\). To check the gradient assertion without boundary assumptions, at density-one points of the equality subset of \(A\) the continuously differentiable difference vanishes and has derivative zero: a nonzero derivative would force nonzero values on a fixed-aperture cone and violate density one. Such points are dense in \(K\). Consequently
\[
                \partial E_\infty\subset S=\{g=0,\ \nabla g=0\}.
                \tag{3}
\]
In particular \(g\) cannot equal \(1/\lambda\) everywhere. Thus \(\lambda>0\) and the nonconstant shell is nonempty. Now \(\lambda\) is real. Globally, \(\operatorname{Im} V\) is compactly supported and solves the homogeneous Helmholtz equation, hence vanishes by the same Fourier argument as in §1. So \(g\) is real and its frequency support is symmetric. It must span all of \(\mathbb R^d\): otherwise \(g\) is constant along a direction perpendicular to its frequencies, and the last point of \(K\) on every ray in that direction starting in \(K\) lies in \(\partial E_\infty\). Then (3) would force \(g=0\) throughout \(K\), contradicting analyticity and its nonzero constant coefficient. It also follows a posteriori that the full period group of \(g\) is discrete, since taking scalar products against \(d\) independent support frequencies embeds it into \(\mathbb Z^d\) by an invertible linear map.

Choose a full basis of \(\Gamma^*\), so \(g(x)=F(z_1,\ldots,z_d)\) in exponential coordinates for a Laurent polynomial \(F\). Nonconstant active exponents lie on a strictly convex ellipsoid in these coordinates. Their convex hull contains the origin in its interior by symmetry and full span. Each proper Newton edge therefore has exactly its two endpoint terms, so its edge polynomial is a squarefree binomial (after a unimodular change of coordinates and a unit monomial, it is a multiple of \(z_1^m-\alpha\) with \(m\ge1,\alpha\ne0\)).

The whole polynomial \(F\) is squarefree. Otherwise \(F=Q^2R\) for a nonunit \(Q\). Choose a direction in the relative interior of the \((d-1)\)-dimensional normal cone of an edge in \(\operatorname{Newt}(Q)\), permitting the whole segment in dimension one. Avoid directions exposing faces of \(\operatorname{Newt}(R)\) of dimension at least two (their cones have dimension at most \(d-2\)), and directions orthogonal to nonparallel edges of \(\operatorname{Newt}(R)\). This is possible because there are finitely many such proper lower-dimensional exclusions in that normal cone. By the Minkowski-sum and initial-face product rules for Newton polytopes, the proper edge polynomial of \(F\) is divisible by a square of the nonmonomial edge factor of \(Q\), a contradiction.

The complex zero set of \(F\) and all its first derivatives has complex codimension at least two in the algebraic torus: on any irreducible factor, its singular locus is proper in characteristic zero, and intersections of distinct irreducible factors have codimension at least two. Exponential coordinates are locally biholomorphic after complexifying \(x\), so the same holds locally for \(g=\nabla g=0\). To give the precise real consequence, at a real point of \(S\), \(\Delta g=1\) by its equation. Thus some \(\partial_{jj}g\ne0\) and \(\partial_jg=0\) is locally a real analytic hypersurface. At least one of the defining functions of \(S\) restricts to a nontrivial analytic function on this graph, since otherwise complexification would contradict the complex codimension bound. Its real zero set is covered by countably many smooth hypersurface patches of the graph: at every zero take a nonzero derivative of least order and use its immediate parent derivative with nonzero gradient. Thus \(S\) is contained in countably many smooth real patches of dimension at most \(d-2\).

Such an \(S\) cannot separate \(\mathbb R^d\): for \(x,y\notin S\), the union of the cones rooted at \(x,y\) through \(S\) has \(d\)-dimensional measure zero (parametrize the patches and the ray parameter in countably many bounded pieces). Choose \(z\) outside these cones; the segments \(xz\) and \(zy\) avoid \(S\). But \(E_\infty\setminus S\) is nonempty and both open and closed in \(\mathbb R^d\setminus S\) by (3), and its complement contains a point of \(K\setminus S\) since \(|K|>0\). This is a contradiction. The two assertions follow.

## 4. Relation to prior results and limitations

- [Brown–Schreiber–Taylor (1973)](https://www.numdam.org/article/AIF_1973__23_3_125_0.pdf) supplies the classical Fourier criterion used here. [Williams (1976)](https://doi.org/10.1007/BF01360881) and [Kolountzakis–Spyridakis (2024)](https://arxiv.org/abs/2404.03405) already cover polytopal Pompeiu sets, whether or not they tile. In particular the convex translational-tiler case was known, since convex translational tiles are polytopes.
- [Fuglede (1974)](https://www.sciencedirect.com/science/article/pii/002212367490072X) relates spectra and tilings by a fixed lattice, while [Kolountzakis–Matolcsi (2006)](https://arxiv.org/abs/math/0406127) show that general translational tiles need not admit a Fourier spectrum. The argument here does not select an exponential basis, require lattice translates or impose periodicity; it derives periodicity of the glued potential under a hypothetical failure. The geometric hole inclusion and squarefree separator are shared with the companion about Fourier-spectral sets; the tiling-to-periodicity step is distinct.
- [Colbrook–Stepaniants (2026)](https://arxiv.org/abs/2608.01579) give a computer-assisted simply connected analytic planar counterexample to the unrestricted Pompeiu and Schiffer conjectures. The theorem here concerns a specific additional geometric hypothesis and does not assert the unrestricted conjectures.
- Targeted searches for translational tiles and Pompeiu, lattice and nonlattice tile Schiffer results, and connected tiles with holes did not locate the general translational theorem. Finite-group analogues of the Fuglede and Pompeiu problems do not address this Euclidean assertion. The proof does not cover arbitrary disconnected measurable tiles for the Pompeiu assertion, weak tiling or multiple tiling, or nontranslational tilings.
