# Eventual monotonicity and logarithmic increments for all polytopal containers

Research note, 17 December 2026. **Not all sample sizes; no change to unrestricted zero-affine-area cases.** Let K be any full-dimensional convex d-polytope, d≥2, and P_n the hull of n uniform independent points. The known Reitzner asymptotic is \( \mathbb E f_k(P_n)\sim C_{K,k}(\log n)^{d-1}\) with \(C_{K,k}>0\). Then
\[
\mathbb E f_k(P_{n+1})-\mathbb E f_k(P_n)
\sim (d-1)C_{K,k}\,\frac{(\log n)^{d-2}}{n},\qquad 0\le k<d .
\tag{1}
\]
In particular every expected face number of an arbitrary polytopal container is eventually strictly increasing. This complements the positive-affine-area result rather than deriving from it.

## 1. Constructibility of the angular cap density

Use the positive angle–section expansion (2)–(3) of [the arbitrary-boundary companion](random-polytope-fvector-arbitrary-boundary.md). After integration in u let \(H_{p,k}(w)=\int_{\mathbb S^{d-1}} F_{p,k}(S(u,w))du\), with \(F=J/|S|\) and \(J=\int_{S^p}\Delta_{p-1}U_{p,k}\). Write \(R_{p,k}(w)=H_{p,k}(w)/w^{p-1}\), so \(\mathbb E T_{p,k}(P_n)=a_{d,p}|K|^{1-p}\,\mathbb E R_{p,k}(B_{p,n})\), where \(B_{p,n}\) is Beta(p,n−p+1).

The angle densities \(H_{p,k}\) are constructible in the sense of Cluckers–Miller, in fact integrals of nonnegative semialgebraic functions in a fixed-dimensional real space. Details:

* A hyperplane cut of a fixed polytope has candidate vertices given by original vertices and edge–plane intersections. Which candidates occur, and which triangulation of the resulting hull to use, can be determined on a finite semialgebraic partition: use a fixed pulling order, with incidences read from orientation determinant signs. Volume is the sum of absolute simplex determinants divided by d!, so the cap mass \(w(u,t)\) is semialgebraic. The section area is likewise semialgebraic using its vertices and simplex Gram determinants. At fixed u each \(0<w<1\) determines the unique interior height \(t(u,w)\); its graph is semialgebraic by the preceding formula. This includes nongeneric directions by the same finite vertex tests (parallel or contained edges are handled by omitting strict crossings and retaining old vertices on the plane).
* Use finitely many semialgebraic sphere charts, partitioning by a signed coordinate of maximal absolute value with deterministic tie choice. On each chart the surface Jacobian \(1/|u_i|\) is semialgebraic and bounded; Gram–Schmidt of the coordinate vectors projected into \(u^\perp\) gives a semialgebraic orthonormal frame there (omit coordinate i). This realizes the S_t in bounded tangent-coordinate regions. At every w in (0,1) their section areas are positive.
* For p≥2 on nondegenerate anchors choose a semialgebraic orthonormal frame of their direction space by Gram–Schmidt on the p−1 anchor differences. Each internal angle at a labeled k-face equals the volume fraction of the unit ball in this frame that lies in the tangent cone to the anchor simplex at the face's barycenter. This cone is the positive hull of the vectors from that barycenter to the p anchors. Its membership is semialgebraic by an existential nonnegative tuple of coefficients, hence Tarski–Seidenberg. Thus \(U_{p,k}\) can be included as an auxiliary unit-ball integration and finite sum. For p=1, use \(F_{1,0}=1\).

The weight \(\Delta_{p-1}/|S|\) and the chart Jacobian are semialgebraic. For each fixed w the integrated function is integrable: the angle boundedness and fixed K diameter give \(F_{p,k}(S)\le C_K |S|^{p-1}\), hence a uniform bound. Apply [Cluckers–Miller, arXiv:0911.4373, Theorem 1.3](https://arxiv.org/abs/0911.4373) to obtain the asserted constructibility. For completeness, on a one-variable interval near zero each globally subanalytic factor has a convergent Puiseux-Laurent series (or vanishes identically). For a positive logarithmic argument write it as \(w^a\) times a positive analytic unit in a root of w. Its logarithm is \(a\log w\) plus another analytic function of that root. Taking a common root denominator in the finite sum defining a constructible function, and collecting the first nonzero Puiseux coefficients, yields
\[
R_{p,k}(w)=w^{-\nu}\left[P(\log(1/w))+O(w^\delta(1+\log(1/w))^M)\right], \qquad w\downarrow0 ,
\tag{2}
\]
with δ>0, real rational ν, a nonzero polynomial P of degree \(\ell\ge0\), and integer M≥0. Its leading coefficient is positive (the section integral is positive). Boundedness of H implies \(\nu\le p-1<p\). The p=1 contribution is constant.

## 2. Transfer to adjacent increments

For \(\beta_{p,n}\) the beta density, write \(x=nw\). On this scale \(\beta_{p,n}(x/n)/n\to x^{p-1}e^{-x}/\Gamma(p)\), dominated by \(C_p x^{p-1}e^{-x/2}\). The exact adjacent density relation is
\[
\beta_{p,n+1}(w)-\beta_{p,n}(w)=
\beta_{p,n}(w)\frac{p-(n+1)w}{n+1-p}.
\]
It follows from (2) by dominated convergence that the expectation of the cap ratio is asymptotic to \(c n^\nu(\log n)^\ell\), where \(c>0\) incorporates \(\Gamma(p-\nu)/\Gamma(p)\). For \(\nu\ne0\) the same signed kernel gives the adjacent difference \(\sim\nu c n^{\nu-1}(\log n)^\ell\), using \(\int_0^\infty(p-x)x^{p-1-\nu}e^{-x}dx=\nu\Gamma(p-\nu)\). The bounded contribution away from small w is exponentially small, and the Puiseux remainder from (2) loses a fixed power of n (one can reduce δ if necessary to retain uniform integrability at x=0).

For \(\nu=0\) and a log monomial \(q\ge1\), subtract \((\log n)^q\) against the signed beta difference, whose total mass is exactly zero. Then
\[
\frac{(\log n-\log x)^q-(\log n)^q}{(\log n)^{q-1}}\longrightarrow -q\log x
\]
pointwise, dominated on \(0<x<n\) by a constant times \(\sum_{j=1}^q|\log x|^j\). The signed kernel times n converges to \((p-x)\) against the gamma density. Since
\[
\int_0^\infty (p-x)(-\log x)\frac{x^{p-1}e^{-x}}{\Gamma(p)}\,dx=1
\]
by differentiation of the gamma recurrence, the adjacent moment difference is \(\sim q(\log n)^{q-1}/n\). The polynomial in (2) can be extended to all \(0<w<1\) for this calculation, at exponentially small tail error near fixed positive w; its constant term contributes identically zero. If \(\nu=0,\ell=0\) there is only the power-smaller remainder. Thus every term's dominant power/log contribution of order \((\log n)^\ell\) with \(\ell\ge1\) has adjacent difference asymptotic to \(\ell/n\) times its coefficient times \((\log n)^{\ell-1}\).

Finally [Reitzner 2005, Adv. Math. 191, 178–208, Theorem 8](https://doi.org/10.1016/j.aim.2004.03.006) proves the stated \(\mathbb E f_k\) log power for every polytope (including nonsimple). Since (2) of the master angle expansion has only positive terms, no component can have \(\nu>0\); the top \(\nu=0\) log degree is d−1 and their combined coefficient is exactly \(C_{K,k}\). Components with \(\nu<0\) and components with smaller log degree give lower-order increments. This proves (1). [Devillers et al. 2013](https://arxiv.org/abs/1211.7020) establish eventual facet monotonicity for a positive power, not the zero-power logarithmic polytopal case. Aiger's d=3 all-body/all-n theorem is stronger in its dimensions; d≥4 is the relevant new scope. Priority screen is preliminary.

## 3. Additional tame-cap criterion

Eventual strict monotonicity (not necessarily the logarithmic increment (1)) follows by the same proof for any convex body K that is globally subanalytic and whose hyperplane cap-mass function \(w(u,t)\) is globally subanalytic. The inverse height is then subanalytic, and \(A(u,t)=|K|\partial_t w(u,t)\) is subanalytic on interior heights because it is a definable partial derivative there; the area is continuous at such heights by rotating the planes to a common chart and using bounded convergence in section interiors. Thus its reciprocal and the full integrand above are subanalytic, and (2) still holds. If K is not a polytope, then a.s. \(f_0(P_n)\to\infty\): the growing sample hull converges to K in Hausdorff distance, and an infinite subsequence with a bounded number of vertices would have a polytopal limit with that bounded number of vertices (take a subsequence of finitely many padded vertex coordinates). Each vertex is incident to a k-face, so \(f_k(P_n)\ge f_0(P_n)/(k+1)\) for simplicial hulls; expectations diverge. Polytopes have divergence from Reitzner. Therefore some positive term has leading exponent \(\nu>0\) or has \(\nu=0,\ell>0\); the dominant term(s) have eventually positive increments by §2 and all others are lower order. No class of all semialgebraic bodies is asserted: parametric integration can introduce log terms in cap mass, and inverse of a constructible function cannot simply be treated as subanalytic.