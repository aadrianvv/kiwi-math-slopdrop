# Approximate orthogonality forces a convex polytope with symmetric facets

Research note, 19 December 2026. [Iosevich–Mayeli, arXiv:2301.09144, §7(ii), p. 13](https://arxiv.org/pdf/2301.09144#page=13) asks whether their zero-density conclusion remains valid if a neighborhood of just one boundary point is smooth and of nonzero Gaussian curvature. In the relative-separated frequency setting (in particular for subsets of any exponential frame), the answer is yes, with no regularity needed elsewhere. In fact there is the following general structural result, with neither smoothness nor symmetry assumed. Their (1.3)–(1.4) imply the uniform little-\(o\) premise below by monotonicity of the radial envelope: for \(t\in[2^j,2^{j+1})\), \(\phi(t)\) is bounded by the \(L^p\) mean on \([2^{j-1},2^j]\), also for \(p=\infty\).

**Theorem.** Let \(K\subset\mathbb R^d\), \(d\ge2\), be a convex body. Let \(A\subset\mathbb R^d\) have uniformly bounded cardinality in every unit ball and positive upper Beurling density. If
\[
  \widehat{1_K}(a-b)=o(|a-b|^{-(d+1)/2})
\]
uniformly along differences \(a-b\) of length tending to infinity, then \(K\) is a centrally symmetric polytope and every facet is centrally symmetric. Here \(\widehat f(\xi)=\int e^{-2\pi i x\cdot\xi}f(x)\,dx\). In particular all \(K\) with the smooth positively curved patch in §7(ii), and all strictly convex \(K\), are excluded. Conversely, for rational polytopes the structural condition is sufficient by the classical lattice multiple-tiling result of Gravin–Robins–Shiryaev (see §5). No sufficiency for general real polytopes or ordinary tiling assertion is made.

For an exponential Bessel family the unit-ball count follows by testing the upper Bessel bound on \(1_K(x)e^{2\pi i z\cdot x}\), since \(|\widehat{1_K}(a-z)|\) is uniformly bounded below near \(z\). A full frame has positive lower density: the lower bound tested at modulations of a nonzero \(g\in C^\infty_c(\operatorname{int}K)\), together with the local count and rapid decay of \(\widehat g\), forces a point of \(A\) in every ball of a sufficiently large fixed radius. The theorem concerns locally count-bounded families, not bare discrete sets with unbounded clustering.

## 1. A weak limit with an atom and a critical finite-difference estimate

Let \(A_R=A\cap B(z_R,R)\) along a sequence \(R\to\infty\) whose cardinalities \(M_R\) satisfy \(M_R\ge cR^d\), and set
\[
 d\mu_R(x)=M_R^{-1}\left|\sum_{a\in A_R}e^{2\pi i a\cdot x}\right|^2\,dx,\qquad
 \widehat\mu_R=M_R^{-1}\sum_{a,b\in A_R}\delta_{a-b}.
\]
Both are positive even measures with uniform mass bounds on translates of a unit ball. On the Fourier side, for each \(a\) there are at most the fixed local-count bound many \(b\)'s with \(a-b\) in any given unit ball. On the physical side, majorize a translated unit-ball indicator by \(\psi(x-z)\), with a fixed nonnegative smooth compactly supported \(\psi\). Expanding the sum gives an upper bound \(M_R^{-1}\sum_{a,b}|\widehat\psi(a-b)|\), bounded by the local count and Schwartz decay. Vague subsequential limits \(\mu,\widehat\mu\) are related by Fourier transform also as tempered distributions, since the uniform local bounds control all Schwartz tails.

The origin has positive mass \(m=\mu(\{0\})>0\). After removing the phase from \(z_R\) in the sum, all summands have real part at least \(1/2\) for \(|x|\le c_0/R\), for a fixed sufficiently small \(c_0\). Hence \(\mu_R(B(0,c_0/R))\ge c_1 M_R/R^d\ge c_2>0\). Against any fixed test which is one near zero, between zero and one and supported in \(B(0,\epsilon)\), the limit has mass at least \(c_2\); then let \(\epsilon\downarrow0\).

Put \(v=1_K*\mu\), an essentially bounded function by the compactness of \(K\) and local mass bound, using the pointwise representative \(\mu(x-K)\). Its distributional transform is \(W=\widehat{1_K}\widehat\mu\). The support of \(\widehat\mu\) is contained in the closure of \(A-A\). By the uniform hypothesis and continuity of the indicator transform, this yields
\[
  |W|(B(\xi,1))=o((1+|\xi|)^{-(d+1)/2})
  \qquad(|\xi|\to\infty),
\]
uniformly in \(\xi\). For any \(\eta\in C^\infty_c\), the ordinary transform of \(\eta v\) is \(\widehat\eta*W\), and has the same pointwise little-\(o\) bound: on \(|\xi-\zeta|\le|\xi|/2\) use the local mass decay for \(W(d\zeta)\) and sum the Schwartz kernel over unit cubes; on the complement use the uniform mass bound and the arbitrarily fast Schwartz tail. Plancherel, with any unit vector \(e\), gives
\[
 \lim_{t\downarrow0}t^{-1}\|(\eta v)(\cdot+te)-\eta v\|_2^2=0. \tag{1}
\]
Indeed bounded frequencies give \(O(t^2)\) in the squared norm, and beyond an arbitrarily large threshold the bound divided by \(t\) is at most an arbitrarily small constant times \(t^{-1}\int_0^\infty\min(1,t^2 r^2)r^{-2}\,dr\), which is constant. The conclusion (1), evenness of \(\mu\), positivity and its atom are all that the remaining geometric proof uses.

## 2. Boundary jumps force finitely many facets

Cover \(\partial K\) by local Lipschitz boundary graph patches, choosing the graph direction \(e\) outward, so \(K\) is below that graph and its outward normal has positive dot product with \(e\) at differentiability points. Convex bodies have such patches around every boundary point (take \(e\) pointing away from an interior ball); the boundary has a tangent plane almost everywhere. For each fixed \(y\in\mathbb R^d\), at \(\mathcal H^{d-1}\)-almost every point of \(\partial K\cap(\partial K+y)\) the two tangent planes exist and agree. This is the basic coincidence property for rectifiable hypersurfaces: almost every point of the intersection is a density point in each hypersurface and its approximate tangent agrees with both. Thus by Fubini, for almost every base point \(x\) on a given patch and for \(\mu\)-almost every \(y\) with \(x-y\in\partial K\), the normals satisfy \(n_K(x-y)=\pm n_K(x)\). Write \(Y_\pm(x)\) for these two classes.

For \(0<\lambda<1\), put \(x^-=x-\lambda te\), \(x^+=x+(1-\lambda)te\). At the preceding almost-everywhere points, the limits for each translated indicator in \(v(x^-)-v(x^+)\) are \(+1\) for \(y\in Y_+(x)\), \(-1\) for \(y\in Y_-(x)\), and zero if \(x-y\notin\partial K\). At a differentiable boundary point this follows from a line transverse to the tangent: the sign of the normal component decides the strict local side. Dominated convergence applies to \(\mu\) on a single compact containing all contributing translations for the patch and \(t\le1\). The resulting jump is
\[
 J(x)=\mu(Y_+(x))-\mu(Y_-(x)).
\]
It vanishes almost everywhere. In fact on any relatively compact subpatch \(x=(u,g(u))\) use \(\eta=1\) nearby in (1). The parameterization \(x^-=(u,g(u)-\lambda t)\) of the strip between \(g-t\) and \(g\) has volume element \(t\,du\,d\lambda\) by Fubini. Fatou applied on this fixed parameter set gives a lower bound \(\int |J(u,g(u))|^2\,du\) for the limit inferior in (1). Lipschitz graph surface measure is equivalent to \(du\). This proves the claimed vanishing, and in particular \(\mu(Y_-(x))\ge m\) almost everywhere because \(0\in Y_+(x)\).

For fixed \(y\), an opposite-normal contact puts \(K\) and \(K+y\) on opposite sides of its hyperplane, so their entire intersection is in that hyperplane. Unless this intersection has positive \((d-1)\)-area, its contact set is negligible. If it has positive area, the hyperplane supports genuine opposite facets \(F_K(n),F_K(-n)\) of \(K\), where \(F_K(n)=\{x\in K:n\cdot x=h_K(n)\}\), and the overlap lies almost everywhere in the relative interiors of these facets and their translates. At an interior overlap point, \(y\) is a difference of relative-interior points, hence lies in the relative interior of the facet
\[
 F_{K-K}(n)=F_K(n)-F_K(-n)
\]
of \(K-K\). This can be seen directly by varying the first point in a small tangential ball while fixing the second. Fubini therefore shows that, for almost every \(x\), all the opposite-normal contribution comes from such interior facet contacts. Since it is at least \(m\), almost the whole boundary is in facets. For every actual facet, of positive area, this same argument gives \(\mu(\operatorname{relint}F_{K-K}(n))\ge m\). These relative interiors are pairwise disjoint, and the total mass in the compact set \(K-K\) is finite. Thus there are only finitely many actual facets and each has an opposite one.

Boundary area has full support on \(\partial K\) by the local Lipschitz graphs. The boundary is therefore contained in the finite closed union of those facets. The intersection of their supporting halfspaces equals \(K\): otherwise, starting at an interior point of \(K\) and moving toward a point of the intersection outside \(K\), the first exit is a boundary point still in the interior of all the halfspaces (the endpoint can first be moved slightly into their interior), a contradiction. This proves polytopality.

## 3. Opposite facet areas agree

Fix one outward unit normal \(n\), identify \(n^\perp\) with the tangential space, let \(t_+>t_-\) be the two extreme heights and \(w=t_+-t_-\). Let \(f_+,f_-\) be the indicators of the two opposite facets after orthogonal projection to \(n^\perp\), and let \(\lambda,\gamma\) be the restrictions of \(\mu\) to \(n\)-heights \(0,w\) projected to \(n^\perp\). They are positive translation-bounded measures on that space: a tangential unit ball on a slice is in a unit ball of the ambient space. The slice at height \(-w\) projects to \(\check\gamma\), where a check reflects through the origin, because \(\mu\) is even.

There is zero jump across any fixed hyperplane, at almost every point of that hyperplane, whenever the two one-sided limits exist in the manner used in §2. The same strip proof applies with the graph constant and arbitrary compact tangential patches. At the two planes of heights \(t_\pm\), a noncoplanar facet of any individual translate contributes only a null section; Fubini gives the same for the full measure, with compact localization as in §2. The coplanar faces contribute with the sign of their outward normal, so the two zero-jump identities are
\[
 f_+*\lambda=f_-*\gamma,\qquad
 f_-*\lambda=f_+*\check\gamma                       \tag{2}
\]
almost everywhere on the whole tangential space.

Test both equations against \(\varphi_L(z)=e^{-|z|/L}\) for \(L\ge1\). Its integral against a translation-bounded measure is finite, by summing unit-ball bounds. Translating its argument by any bounded \(b\) changes it by a multiplicative factor between \(e^{-|b|/L}\) and \(e^{|b|/L}\). Thus the first equation yields
\[
 |F_+|\,\lambda(\varphi_L)
   =e^{O(1/L)}|F_-|\,\gamma(\varphi_L),
\]
while the second yields the same statement with \(|F_+|,|F_-|\) interchanged because \(\check\gamma(\varphi_L)=\gamma(\varphi_L)\). The notation \(|F_\pm|\) here means the \((d-1)\)-area. The moments are positive because \(\lambda\) contains the origin atom and (2) forces \(\gamma\ne0\). Dividing and letting \(L\to\infty\), we get equal opposite areas. Minkowski uniqueness for surface area measure now gives that \(K\) and \(-K\) are translates, i.e. \(K\) is centrally symmetric.

## 4. Each facet is centrally symmetric

Translate \(K\) to center it at zero, so \(f_-=\check f_+\). Fix a tangent unit vector \(u\) which is an outward facet normal of the \((d-1)\)-dimensional polytope with indicator \(f_+\). Let \(\sigma_+,\sigma_-\) be Euclidean \((d-2)\)-dimensional area measures on its facets of normals \(u,-u\), interpreted as zero if the corresponding facet is absent. Use the actual supporting sites in \(n^\perp\), not their translates to another plane. In tangential dimension one these are endpoint counting measures.

Differentiate the first identity (2) distributionally along \(u\), and restrict the resulting signed measures to their parts on hyperplanes perpendicular to \(u\). For any positive translation-bounded measure \(\tau\), write \(\tau^u\) for the sum of its restrictions to the \(u\)-height planes with positive mass. These planes are countable by compact exhaustion and local finiteness. Convolution of the measure on a facet not perpendicular to \(u\) with \(\tau\) gives no mass to any such plane: for each translate the section has zero surface measure, so apply Fubini. For a facet perpendicular to \(u\), supported on one \(u\)-height, the part of its convolution carried by these planes is exactly its convolution with \(\tau^u\). One may take a single common countable union of the planes carrying any of the latter terms, so the restriction is valid for signed sums as well. All these convolutions are locally finite since the facet measures are finite and compactly supported. The usual indicator derivative sign (inward minus outward) thus gives, upon multiplying by \(-1\),
\[
 (\sigma_+-\sigma_-)*\lambda^u
    =(\check\sigma_- -\check\sigma_+)*\gamma^u .      \tag{3}
\]
Test against the same positive slowly varying \(\varphi_L\) on \(n^\perp\). If \(a,b\) are the total areas of \(\sigma_+,\sigma_-\), the result is
\[
 |a-b|\big(\lambda^u(\varphi_L)+\gamma^u(\varphi_L)\big)
 \ \le\ O(1/L)(a+b)\big(\lambda^u(\varphi_L)+\gamma^u(\varphi_L)\big).
\]
Here the inequality is obtained by separately estimating each of the four positive convolutions using the multiplicative translation bound. The common factor is finite and positive because \(\lambda^u\) still contains the origin atom. Hence \(a=b\); in particular the opposite facet is present. Every tangent normal gives this equality, so apply Minkowski uniqueness within the facet's \((d-1)\)-dimensional affine span to match it to its reflection up to translation. In dimension one a segment is already symmetric. This finishes the theorem.

## 5. Exact-prior distinction and a rational converse

The weak-limit method is inspired by the diffraction argument of [Lev–Matolcsi, Acta Math. 228 (2022), Theorems 1.3, 1.5 and 4.1](https://arxiv.org/abs/1904.12262). For exact spectra they establish a true weak tiling; [Kolountzakis–Lev–Matolcsi (2025), §2, especially Theorem 2.2](https://arxiv.org/pdf/2506.23631#page=3) and [Gravin–Robins–Shiryaev (2012), Theorem 1.1](https://arxiv.org/pdf/1103.3163#page=3) establish the same symmetry conclusions under true weak tiling or multiple tiling hypotheses, respectively. Neither tiling hypothesis has been assumed or inferred here. The critical Fourier estimate gives only (1); positivity and the atom are what make the absence of local jumps imply the geometric conclusions. A focused search found no earlier all-convex approximate result under this frequency-difference premise.

For a rational polytope, [Gravin–Robins–Shiryaev Theorem 1.2](https://arxiv.org/pdf/1103.3163#page=3) supplies a lattice multiple tiling when the two symmetry conclusions hold. If the lattice is \(\Lambda\), Fourier coefficients of the constant periodization give \(\widehat{1_K}=0\) on \(\Lambda^*\setminus\{0\}\); \(A=\Lambda^*\) has positive density and meets our hypothesis exactly. Ordinary translational tiling would be a strictly stronger and false necessity here: a rational centrally symmetric octagon (e.g. the planar zonotope generated by \((1,0),(0,1),(1,1),(1,-1)\)) qualifies, but cannot properly tile the plane by translations.