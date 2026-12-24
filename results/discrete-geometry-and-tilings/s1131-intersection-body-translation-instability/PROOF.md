# Small translations destroy convexity of intersection bodies of polytopes in every dimension \(d\ge3\)

**Theorem.** In every \(d\ge3\) there is a full-dimensional origin-symmetric polytope \(P\) with \(IP\) strictly convex and with \(I(P+t)\) nonconvex for all sufficiently small positive translations \(t\) along one fixed ray. Here \(\rho_{IP}(u)=\operatorname{vol}_{d-1}(P\cap u^\perp)\) for unit \(u\).

This is a counterexample to the **polytope case itself** of [Brandenburg–Meroni, Remark 5.5, J. Algebraic Combin. 60 (2024), 127–143](https://link.springer.com/article/10.1007/s10801-024-01328-9). Their assertion that small translations preserve convexity when \(IP\) is strictly convex lacks uniform control as the two test directions coalesce. Dimension \(2\) cannot furnish a polytopal example of this type, since the intersection body of a centered symmetric planar polygon is twice a rotation of it. This does not assert instability of the centered regular icosahedron or classify other placements. The [general convex-body counterexample](brandenburg-meroni-small-translation-counterexample.md) uses a different local profile; the following proof gives one polytopal construction for all relevant dimensions.

## 1. A buffered polytope with strict intersection body at the center

Use coordinates \((x,y,z)\in\mathbb R\times\mathbb R\times\mathbb R^k\), \(k=d-2\ge1\), and \(W=\{y=0\}\). Set \(a=\gamma=1/[4(k+1)]\), and use the two antipodal pairs of inequalities
\[
 |x+ay|\le1,\qquad |x-ay|\le1
\]
to describe \(Q=\{|x|+a|y|\le1\}\) in the \((x,y)\)-plane. In \(W\) first use the unperturbed polytope
\[
 C_0=\{(x,z): |z_j+\gamma x|\le1,\ |z_j-\gamma x|\le1,\ 1\le j\le k\}
     =\{(x,z): |z_j|\le1-\gamma|x|,\ 1\le j\le k\}.
\]
Let \(C\) be the intersection of these \(2k\) strips after an arbitrarily small generic perturbation of their normals **within \(W\)**, keeping the right sides 1 and the strips origin symmetric. Choose the perturbed normals so any \(k+1\) distinct pairs are independent in \(W\), and any \(k\) of their \(z\)-projections are independent in \(Z\). Conditions with too few rows to choose the indicated number are unnecessary. These conditions are open and dense in the finite list of normals. They imply independence for every smaller list as well because \(2k\ge k+1\).

For the raw model, at \(|x|\le1\) the squared Euclidean radius in \(W\) is at most
\[
 R_0^2=\max\{k,\ 1+k(1-\gamma)^2\}.
\]
Indeed \(x^2+k(1-\gamma|x|)^2\) is convex in \(|x|\in[0,1]\). Also \(R_0^2<(k+1)/(1+\gamma^2)\): the first term uses \(k\gamma^2<1\); subtracting the product of the second with \(1+\gamma^2\) from \(k+1\) gives \(2k\gamma-(2k+1)\gamma^2+2k\gamma^3-k\gamma^4>0\). Choose numbers
\[
 r<(1+\gamma^2)^{-1/2},\qquad
 R_0<R_{\mathrm{in}}<R_{\mathrm{out}}<\sqrt{k+1}\,r .
\]
The perturbation is so small that every strip in \(Q\) and \(C\) contains \(rB^d\) when extended to \(\mathbb R^d\), that \(C\cap\{|x|\le1\}\) lies in a ball in \(W\) of radius strictly smaller than \(R_{\mathrm{in}}\), and that \((1/(2\gamma),0_Z)\) still belongs to \(C\). The second assertion follows by compact stability of the strip intersection: the raw \(C_0\) is bounded with an inner ball, and the nearby finite strip systems admit arbitrarily close radial multiplicative bounds. The last assertion has raw slack \(1/2\).

Choose one more symmetric strip polytope \(R\) with \(R_{\mathrm{in}} B^d\subset R\subset R_{\mathrm{out}}B^d\), by a fine spherical net and arbitrarily small generic perturbation of its normals. Specifically, any linearly independent subset of the prescribed \(Q,C\) normals remains independent on adjoining any distinct \(R\) normals as long as the number of rows is at most \(d\). This finite list of open dense conditions can be imposed simultaneously with the geometric inclusions. Define
\[
 P=\{(x,y,z):(x,y)\in Q,\ (x,z)\in C\}\cap R . \tag{1}
\]
Then \(rB^d\subset P\subset R_{\mathrm{out}}B^d\).

We invoke the [centered facet criterion](brandenburg-meroni-strict-intersection-body-facet-criterion.md), specifically its sufficient spanning condition: \(IP\) is strictly convex if for every central hyperplane \(H\) the normals of the facets of \(P\) whose cuts by \(H\) have dimension \(d-2\) span \(\mathbb R^d\). Call those facets forced at \(H\).

The section \(P\cap H\) is not a parallelepiped. In dimension \(m\), a centered parallelepiped \(A[-1,1]^m\) between \(rB^m\) and \(R_{\mathrm{out}}B^m\) requires \(R_{\mathrm{out}}\ge\sqrt m\,r\): the supporting distances of the cube facets give \(\lVert\mathrm{row}_i(A^{-1})\rVert\le1/r\), hence \(\lVert Ae_i\rVert\ge r\); the average of \(\lVert A\varepsilon\rVert^2\) over all sign vertices is \(\sum_i\lVert Ae_i\rVert^2\ge mr^2\). Here \(m=d-1=k+1\), and the strict reverse inequality holds. A centered \(m\)-polytope with at most \(m\) antipodal facet pairs is necessarily a parallelepiped (boundedness forces its \(m\) strip normals to be independent). Thus there are at least \(d\) pairs of facets of \(P\cap H\), each from a different forced pair of \(P\).

Any \(d\) distinct pairs of input normals not all from \(C\) are independent. To check the prescribed normals, with one \(Q\) row use that it is outside \(W\); with both \(Q\) rows use that they span the \((x,y)\)-plane and the remaining \(z\)-projections are independent. With no \(Q\) rows any list of at most \(k+1\) \(C\) rows is independent. The choice of \(R\) completes every mixed list. Redundant defining strips can be discarded without affecting this check.

Finally the forced pairs at \(H\) cannot all be from \(C\). Otherwise the defining facets of \(P\cap H\) would all come from restricting the \(C\) inequalities, so those inequalities alone would describe \(P\cap H\) within \(H\). If the \(y\)-axis is contained in \(H\), they leave that whole axis unbounded. If it is not, orthogonal projection \(H\to W\) is a linear isomorphism, and the lift of \((1/(2\gamma),0_Z)\in C\) satisfies all these constraints but violates \(|x|+a|y|\le1\). Both cases are impossible. We can therefore choose \(d\) forced pairs not all from \(C\), which span. This proves strict convexity of \(IP\).

## 2. A small translation gives a nonconvex gauge

Write \(w(s)=|\{z:(s,z)\in C\}|_k\); it is even by origin symmetry of \(C\). Near \(s=1\), \(w,w'\) vary continuously with the defining normals under the above perturbation. Here are the details. The raw fiber on a fixed small interval about \(s=1\) is the nondegenerate cube \([-1+\gamma s,1-\gamma s]^k\). Exactly \(2k\) halfspaces give its facets and the other \(2k\) halfspaces have uniformly positive slack on that cube. After a sufficiently small perturbation these latter constraints remain inactive. Each raw cube vertex is the transverse intersection of one facet from each of the original coordinate pairs; these vertices persist with the same strict inequalities in all other facet rows. No new vertices can appear: a different prospective set of \(k\) active rows would include two oppositely facing original coordinate rows whose simultaneous tightness is impossible in the bounded fibers, uniformly on the chosen interval. The vertex coordinates are affine in \(s\) and continuous in the normals, with a fixed face lattice. Taking the same pulling triangulation gives a volume polynomial in \(s\) near 1 with coefficients continuous in the normals. In the raw case \(w(s)=2^k(1-\gamma s)^k\) there, so
\[
 2w(1)+w'(1)=2^k(1-\gamma)^{k-1}\bigl(2-(k+2)\gamma\bigr)>0.
\]
Consequently, for a fixed sufficiently small generic perturbation, \(2w(p)+p w'(p)>0\) uniformly for \(p\) sufficiently close to 1.

Translate by \(t=(0,h,0_Z)\), \(0<h\ll1\), and consider the central hyperplane \(\{y=\theta x\}\) with \(|\theta|<h/4\). In pretranslation coordinates, \(y=\theta s-h\) at \(x=s\), so \(\theta s-h<0\) throughout the \(Q\) chord (it has \(|s|\le1\)). With \(p=1-ah\) the exact range of \(s\) is
\[
 -\frac{p}{1+a\theta}\le s\le\frac{p}{1-a\theta}.
\]
The \(R\) constraints are inactive throughout this section of the first two factors in (1): \((s,z)\in C\) with \(|s|\le1\) lies strictly within the uniform \(R_{\mathrm{in}}\)-buffer, and \(|y|=|\theta s-h|\) is uniformly small in pretranslation coordinates. The sectional \(Z\)-fiber volume is exactly \(w(s)\).

Let \(J\) be rotation by \(\pi/2\) in the \((x,y)\)-plane. In the \(J(1,\theta)\) direction, the intersection-body gauge is \(1/F_h(\theta)\), where
\[
 F_h(\theta)=\int_{-p/(1+a\theta)}^{p/(1-a\theta)} w(s)\,ds .
\]
The section-volume Jacobian is \(|(1,\theta)|\), which cancels the norm of the gauge vector. Writing the integral as the sum of two identical primitives evaluated at the two positive endpoints gives
\[
 F_h'(0)=0,\qquad
 F_h''(0)=2a^2p\,[2w(p)+p w'(p)]>0.
\]
Therefore \((1/F_h)''(0)<0\) for every sufficiently small positive \(h\). The vectors \(J(1,\theta)\) form an affine line, so this violates convexity of the gauge of \(I(P+t)\). The translated origin is interior for these shifts. This proves the theorem.
