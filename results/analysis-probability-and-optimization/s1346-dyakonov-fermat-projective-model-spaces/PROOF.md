# Arbitrary Fermat exponents in Hardy model spaces

17 December 2026. Research draft, independently proof-checked (including the projective-curve extension).

**Theorem 1.** For every integer \(n\ge3\) there is a Blaschke product \(\Theta\) and a linearly independent triple \(F,G,H\in K^\infty_\Theta\) such that
\[
 F^n+G^n=H^n .
\]
In particular this works simultaneously for all \(1\le p\le\infty\) at each fixed exponent. For \(n\ge4\), the boundary spectrum of \(\Theta\) is a Cantor subset of \(\mathbb T\) of zero arclength and positive logarithmic capacity. The triple has no simultaneous zero in the disk.

**Theorem 2 (projective version).** Let \(X\subset\mathbb{CP}^N\) be any smooth connected complex projective curve, in the given embedding. There is a Blaschke product \(\Theta\) and \(F_0,\ldots,F_N\in K^\infty_\Theta\) with no simultaneous zero, such that \([F_0:\cdots:F_N]\) is a nonconstant holomorphic map into \(X\). Thus if \(X\) is nondegenerate these functions are linearly independent. In particular every smooth complex plane curve of degree at least two occurs, not only real forms of the Fermat curve.

The question is [Dyakonov, Oberwolfach Report 49/2010, printed p. 2870, Problem 2](https://publications.mfo.de/bitstream/handle/mfo/3207/OWR_2010_49.pdf?isAllowed=y&sequence=1#page=58), restated in [*Two Problems on Coinvariant Subspaces of the Shift Operator*, IEOT 78 (2014), Problem 2](https://arxiv.org/pdf/1401.8031#page=3). Dyakonov established the finite-Blaschke case of nonexistence by polynomial/rational Fermat. [Garcia, arXiv:2608.11653](https://arxiv.org/abs/2608.11653) and [arXiv:2610.17180, Theorem 1.1](https://arxiv.org/pdf/2610.17180#page=2) prove nonexistence in every degree at least four if the boundary spectrum has zero logarithmic capacity, and in degree three if that spectrum has at most one point. [Ferudun, 17 October 2026, OWR-4531-016](https://doi.org/10.5281/zenodo.23431590) already gives bounded, linearly independent cubic examples with a two-point boundary spectrum, using elliptic functions. The prior settles the existential *cubic* negative answer; the advance here is the full range of higher exponents and projective curves. Our spectra in higher genus have positive capacity, and are not covered by Garcia's prohibition. Targeted checks for higher examples and Schottky/model-space constructions found no exact prior, but no exhaustive priority claim is made.

We use \(K^\infty_\Theta=H^\infty\cap\Theta\,\overline{H^\infty_0}\), in almost-everywhere boundary-value notation, where \(H^\infty_0=zH^\infty\). Thus \(F\in H^\infty\) belongs to this space if \(\Theta(\zeta)\overline{\zeta}\,\overline{F(\zeta)}\) is the boundary trace of an \(H^\infty\) function.

## 1. Real Schottky domains and their orbit Blaschke products

Let \(Y\) be a compact connected real Riemann surface with a real point, with antiholomorphic involution \(\sigma\). By the strict uniformization theorem and Proposition 6.2 of [Huisman, *The Strict Uniformization of Real Algebraic Curves*, §6](https://huisman.perso.math.cnrs.fr/rech/publications/surac.pdf#page=12), there are a real loxodromic Kleinian group \(\Gamma\le\mathrm{PGL}_2(\mathbb R)\), its ordinary set \(\Omega=\widehat{\mathbb C}\setminus\Lambda\), and an unbranched quotient \(\pi:\Omega\to Y=\Omega/\Gamma\). The group is free of finite rank \(g(Y)\) (his Proposition 4.1 and Remark 6.3); \(\Lambda\) is a nowhere dense subset of the real circle; and the equivariance and strictness give
\[
 \pi(\bar w)=\sigma(\pi(w)),\qquad
 \pi^{-1}(Y^\sigma)=\Omega\cap\widehat{\mathbb R}. \tag{1}
\]
This applies to the nondividing real case as well: members of \(\Gamma\) are allowed to exchange the two half-planes. The disk-preserving subgroup after Cayley conjugation has index at most two and the same limit set. For \(g(Y)\ge2\) it is a finitely generated nonelementary Fuchsian group of the second kind, with no parabolics. Its limit set has zero arclength by [Beardon, *Inequalities for certain Fuchsian groups*, Acta Math. 127 (1971), pp. 223–224](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6120-11511_2006_Article_BF02392054.pdf#page=2); it has positive Hausdorff dimension by the Beardon bounds recorded in [Patterson, *The limit set of a Fuchsian group*, §4, (4.1)](https://projecteuclid.org/journals/acta-mathematica/volume-136/issue-none/The-limit-set-of-a-Fuchsian-group/10.1007/BF02392046.pdf#page=8). Positive Hausdorff dimension implies positive logarithmic capacity, by the Frostman measure criterion. The genus-one loxodromic cyclic group has a two-point limit set; in genus zero the group is trivial. In every case the exceptional set is arclength-null. The nonelementary Schottky limit set is Cantor.

Conjugate everything by \(z=(w-i)/(w+i)\). We retain \(\Omega,\Lambda,\Gamma,\pi\) for the conjugate data, with \(\Omega\) now containing the open disk and its exterior, \(\Lambda\subset\mathbb T\), and the reflection \(\iota(z)=1/\bar z\). Write \(\Gamma_+\) for the subgroup preserving \(\mathbb D\). Every orbit \(\Gamma_+a\) of an interior point satisfies
\[
 \sum_{\gamma\in\Gamma_+}(1-|\gamma a|)<\infty . \tag{2}
\]
Here is an elementary proof of the needed summability. Choose a nonempty open arc \(J\subset\mathbb T\setminus\Lambda\) small enough that its \(\Gamma_+\)-translates are pairwise disjoint. This is possible by the free, properly discontinuous action on \(\Omega\). A disk automorphism satisfies
\[
 |\gamma'(\zeta)|=\frac{1-|\gamma^{-1}(0)|^2}{|\zeta-\gamma^{-1}(0)|^2}
 \ \ge\ \tfrac14(1-|\gamma(0)|^2),\qquad |\zeta|=1,
\]
using \(|\gamma^{-1}(0)|=|\gamma(0)|\). Integrate on \(J\) and sum: the lengths of all its translates sum to at most \(2\pi\). At \(a\) rather than zero, writing \(b=\gamma^{-1}(0)\),
\[
 1-|\gamma(a)|^2=(1-|\gamma(0)|^2)\frac{1-|a|^2}{|1-\bar b a|^2}
 \le (1-|\gamma(0)|^2)\frac{1+|a|}{1-|a|}.
\]
This gives (2). In the elementary cases the same arc argument works.

## 2. Turning meromorphic coordinates into a common model-space lift

Let \(u_0,\ldots,u_N\) be meromorphic functions on \(Y\) with no poles on \(Y^\sigma\). Set \(U_j=u_j\circ\pi\) on \(\Omega\), and \(U_j^\#(z)=\overline{U_j(\iota(z))}\) there, with the usual charts at \(0,\infty\). By (1) in the new coordinates, \(U_j^\#\) is the pullback of the meromorphic function \(y\mapsto\overline{u_j(\sigma(y))}\) on \(Y\). For either list, the pole set in \(\mathbb D\) has finitely many \(\Gamma_+\)-orbits: every pole downstairs has at most one orbit of lifts in a given half, since a deck map taking two interior lifts to each other must preserve that half. For poles in the disk of the first list put the maximum of the orders at each pole into the zero divisor of \(B_+\); use the analogous divisor of the second list for \(B_-\). These are Blaschke products, by (2). An empty product is one.

Both \(B_+U_j\) and \(B_-U_j^\#\) are bounded holomorphic on \(\mathbb D\). To check boundedness it suffices to discuss the first pair. Choose disjoint small coordinate neighborhoods of the finitely many poles downstairs, avoiding the real locus; outside those neighborhoods the functions \(u_j\) are bounded by compactness. At a pole \(a\) in the disk, use a sufficiently small hyperbolic disk \(D(a,\rho)\) on which the quotient has a single chart, with the same \(\rho>0\) and uniform chart constants across each orbit, by transport with the isometric deck maps and finiteness of orbit representatives. More explicitly, first choose embedded charts on disks of a common radius at the representatives; then take the coordinate neighborhoods downstairs so small that every lifted component is contained in one of the transported disks. The exact local pole expansion gives \(|U_j(z)|\le C\,d_{\mathbb D}(z,a)^{-m_a}\) on the smaller lifted neighborhoods, where \(m_a\) is the maximum pole order. Indeed the chart coordinate centered at \(a\) is locally comparable in absolute value to hyperbolic distance, uniformly by transport. But on that neighborhood
\[
 |B_+(z)|\le |b_a(z)|^{m_a}
 =\tanh(d_{\mathbb D}(z,a)/2)^{m_a}.
\]
Multiplication bounds the ratio; the canceled poles are removable. The other list is identical.

Define
\[
 \Theta(z)=zB_+(z)B_-(z),\qquad F_j(z)=B_+(z)U_j(z).
\]
For almost every \(\zeta\in\mathbb T\), \(\zeta\notin\Lambda\), the meromorphic coordinates are analytic across \(\zeta\) (their poles avoid the ordinary boundary by strictness), \(U_j^\#(\zeta)=\overline{U_j(\zeta)}\), and the Blaschke products have unimodular boundary values. Hence
\[
 \Theta(\zeta)\overline{\zeta}\,\overline{F_j(\zeta)}
   =B_-(\zeta)U_j^\#(\zeta).
\]
The right side is an \(H^\infty\) trace, proving \(F_j\in K^\infty_\Theta\). The extra \(z\) in \(\Theta\) supplies the zero at the origin in the conjugate Hardy factor, and the ordinary intervals supply matching traces across the circle outside a null set.

Suppose now the \(u_j\) have the form \(X_j/\ell\) for a nonconstant holomorphic map \(\psi:Y\to X\subset\mathbb{CP}^N\), where \(X_j\) are the homogeneous coordinates of \(\psi\) and \(\ell\) a projective linear form not vanishing on \(\psi(Y^\sigma)\). Away from the zeros of \(\ell\circ\psi\), the coordinates \(U_j\) have no simultaneous zero and \(B_+\) has no other zeros. At a zero of \(\ell\circ\psi\), in a local trivialization at least one homogeneous coordinate is nonzero; its pole order is thus the full order of the denominator zero. Multiplying by \(B_+\) of exactly the maximal pole order gives a nonzero component there too. It follows that \([F_0:\cdots:F_N]=\psi\circ\pi\) on the disk, first away from the poles and then everywhere by continuation. This is nonconstant because \(\pi\) is locally unbranched and \(\psi\) is nonconstant. Its image contains an open subset of \(X\); any linear relation would force \(X\) into the corresponding hyperplane. Also, \(\sum_j \ell_j F_j=B_+\) for the coefficients \(\ell_j\) of the linear form.

For \(Y\) of genus at least two and such a nonconstant projective map, at least one \(u_j\) has a pole: holomorphic functions on a compact surface are constant. Since ordinary-boundary poles are excluded, either that pole has a lift inside the disk or its reflection gives a disk pole for the second list. The boundary accumulation set of any one \(\Gamma_+\)-orbit of interior points is exactly \(\Lambda\) (the orbit definition of the common limit set; changing the interior base point keeps the orbit points at bounded hyperbolic distance). Other zeros are only finitely many orbits, so the boundary spectrum of the pure Blaschke product \(\Theta\) is exactly \(\Lambda\).

For Theorem 1 use \(Y=X=\{X^n+Y^n=Z^n\}\), equipped with ordinary conjugation, and \(\psi\) the identity. It is smooth by its partial derivatives, has real points, and is nondegenerate. The explicit denominator \(\ell=X+iY\) vanishes at a real projective point only at \([0:0:1]\), not on this curve. Therefore the construction gives the required identity by homogeneity and continuation, the triple is independent, and its higher-degree genus \((n-1)(n-2)/2\) is at least three. This completes the proof of Theorem 1.

## 3. A real cover for an arbitrary complex curve

This section only extends the projective scope; it is not needed for any exponent in Theorem 1. Let \(X\subset\mathbb{CP}^N\) be smooth and connected. Form the smooth projective surface \(X\times\bar X\) with real involution \((x,y)\mapsto(\bar y,\bar x)\). Embed it by Segre, regarding \(x\otimes y\) as a matrix; the involution is induced by \(M\mapsto\bar M^{\mathsf T}\). Its real fixed points include \((x,\bar x)\). A real hyperplane in this real form is given by \(\operatorname{tr}(TM)=0\) with \(T\) Hermitian; the sign of \(\operatorname{tr}(T x\bar x^{\mathsf T})\) is well-defined on a projective line \(x\), since a rescaling multiplies it by a positive number.

Pick two distinct normalized points \(x_0,x_1\) in \(X\). The Hermitian form \(T=x_0x_0^*-x_1x_1^*\) has opposite strict signs there, because \(|x_0^*x_1|<1\). This persists in an open set of real hyperplanes. By the smooth and irreducible hyperplane-section theorem (Bertini for the very ample Segre linear system), a generic complex hyperplane cuts a smooth connected curve. The bad hyperplanes are a proper complex algebraic set and cannot contain a real open set in the Hermitian real form, which is a full-dimensional totally real projective form. Indeed in any real affine chart a holomorphic polynomial vanishing on an open real set vanishes identically. Choose a smooth connected invariant section \(Y\) within the strict-sign open set. Along a path in \(X\) from \(x_0\) to \(x_1\), the Hermitian form vanishes somewhere, so \(Y\) has a real point. Projection \(\psi:Y\to X\) is nonconstant: a vertical irreducible curve would have to be a whole fiber \(\{x\}\times\bar X\), whereas this hyperplane divisor meets a generic vertical fiber in a nonempty finite set, by its positive degree on that fiber. Thus \(Y\) with its real involution fulfills the hypotheses of §1.

Choose \(\ell\) not vanishing on \(\psi(Y^\sigma)\). Indeed \(Y^\sigma\) is a compact smooth real one-manifold. The hyperplanes through its image are the image of the incidence bundle over it with fiber \(\mathbb{CP}^{N-1}\), of real dimension \(2N-1\), in the dual projective space of dimension \(2N\). They form a measure-zero subset by smoothness. Use the resulting \(\ell\) in §2. This proves Theorem 2.