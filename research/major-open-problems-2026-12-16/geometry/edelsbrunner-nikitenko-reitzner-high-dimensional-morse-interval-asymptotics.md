# Exact high-dimensional asymptotics of every fixed-type Poisson–Delaunay Morse interval

Research proof, 19 December 2026.

[Edelsbrunner–Nikitenko–Reitzner, Adv. Appl. Probab. 49 (2017), 745–767, §6 Question 1](https://pub.ista.ac.at/~edels/Papers/2017-J-04-Poisson.pdf#page=18) ask for the large ambient dimension asymptotics of their Morse interval intensities \(C_{\ell,k}^n\) and simplex intensities \(D_j^n\). This note treats all **fixed** interval indices; a companion treats every fixed \(D_j^n\) and the true smallest-empty-radius law. The source's exact finite-dimensional expectation in equation (3) is an input. Subsequent exact expected ordinary face-number formulas and the high-dimensional exponential base of fixed-codimension Voronoi faces are distinct; see [Kabluchko (2021)](https://doi.org/10.1016/j.aim.2021.107612) and [Irlbeck–Kabluchko–Müller (2025), Theorem 6](https://arxiv.org/pdf/2506.02607#page=4). No uniform growing-index interval asymptotic is claimed.

**Theorem.** For every pair of fixed integers \(1\le\ell\le k\), as ambient dimension \(n\to\infty\),
\[
 C_{\ell,k}^n\sim \binom{k-1}{\ell-1}a_\ell n^{(\ell-1)/2}v_\ell^n,\qquad
 v_\ell=\frac{(\ell+1)^{(\ell+1)/2}}{\ell^{\ell/2}},\qquad
 a_\ell=\frac{2^{\ell/2}\pi^{(\ell-1)/2}}
              {\sqrt{\ell}(\ell+1)^{1+\ell/2}}.                       \tag{1}
\]
As in the source \(C_{0,0}^n=1\), \(C_{0,k}^n=0\) for \(k>0\). The interval intensity per unit volume is \(\lambda C_{\ell,k}^n\) at Poisson intensity \(\lambda\).

## 1. The exact constrained maximum

Use \(q=k-\ell\), \(p=\ell+1\), \(\sigma_i=|S^{i-1}|\), and let \(D(U)\) denote \(k!\) times the volume of a \(k\)-simplex with vertices \(U=(u_1,\ldots,u_{k+1})\) on \(S^{k-1}\), equivalently the absolute determinant of their augmented columns \((u_i,1)\). A facet opposite \(u_i\) is visible from zero exactly when its origin barycentric coefficient is negative. Fix a labelled pattern of \(q\) negative coefficients. Its constrained determinant supremum is \(v_\ell\), with maximizers in its closure precisely the labeled regular \(\ell\)-simplex centered in an \(\ell\)-plane with its \(p\) positive vertices, and an orthonormal basis of the perpendicular \(q\)-plane with its remaining vertices. Their barycentric coefficients are zero.

For the upper bound maximize over all nondegenerate configurations satisfying the weak sign inequalities, admitting their degenerate limits with determinant zero. This compactification has a maximizer with positive determinant, since the perturbation below gives strict, nondegenerate examples. The lower bound will show its equality configurations are approximable from the required strict region. At a maximizer let \(L\) be the affine span of the vertices with nonzero barycentric coefficient. This span contains zero, hence is linear; these core vertices have affine dimension \(l\) if their number is \(l+1\). Necessarily \(l\ge1\): a single unit vertex cannot span zero. The other vertices' projections to \(L^\perp\) are linearly independent. The determinant factors as the \(l!\)-volume determinant of the core times the absolute determinant of these remaining projections. Varying the core inside \(S(L)\), with the other vertices fixed and sufficiently near the maximizer, keeps its affine span \(L\), the zero coefficients zero and the nonzero signs unchanged. Thus the core is an unconstrained local volume maximum on the sphere of \(L\).

Every such nondegenerate local maximum is regular. For \(l=1\) this is the two antipodes. Otherwise the derivative of log absolute augmented determinant with respect to the \(i\)-th vertex is the linear part \(a_i\) of its barycentric coordinate. Stationarity gives \(a_i=c_i u_i\), with \(c_i\ne0\) because this affine coordinate takes both values zero and one. For each \(i\), \(u_i\cdot u_j\) is constant over \(j\ne i\); by symmetry it is one common number. The Gram matrix has rank \(l\) and distinct vertices, so this number is \(-1/l\). All core barycentric coefficients at zero are therefore positive. This forces \(l\le\ell\), because the \(q\) prescribed negative coefficients must all be zero at the maximum. The core determinant is \(v_l\); the remaining projected determinant is at most one by Hadamard. Since \(v_l\) is strictly increasing (differentiate \(2\log v_l=(l+1)\log(l+1)-l\log l\) in real \(l>0\)), the maximum is no greater than \(v_\ell\). Equality forces \(l=\ell\) and the remaining unit vectors to be perpendicular orthonormal. Conversely, move the \(p\) core vertices together to \(\sqrt{1-|b|^2}u_i+b\) with \(b\) a small positive linear combination of each perpendicular basis vector, preserving unit norm. The core coefficient sum is \(1/(1-\sum_j b_j)>0\) and the perpendicular coefficients are \(-b_j/(1-\sum b_j)<0\). Individual core coefficients remain positive by continuity. This approximates the equality configuration within the prescribed *strict* sign region. For \(q=0\) no perturbation is needed. A pattern with only one positive coefficient and at least one negative is impossible: the equation for that unit vertex, multiplied by its positive coefficient, represents it by the other vertices with total absolute negative coefficients strictly smaller.

## 2. Local saddle integral and the fixed-type ratio

Let \(D_l(x)=l!\operatorname{Vol}_l(x)\) for \(l+1\) unit vectors in dimension \(l\). Put \(m=n-k+1\). Near the maximum in §1 write each core vertex uniquely as \(b+\sqrt{1-|b|^2}\,x_i\), where \(L\) is the linear direction of their affine span, \(b\in L^\perp\), and \(x_i\in S(L)\). Write the other vertices \(y_j+z_j\) with \(y_j\in L\), \(z_j=\sqrt{1-|y_j|^2}\,\eta_j\in L^\perp\), and let \(Z\) have columns \(z_j\). With \(a=Z^{-1}b\), subtracting a core base vertex from the other vertices and taking the perpendicular determinant gives the exact formula
\[
  D(U)=D_\ell(x)(1-|Za|^2)^{\ell/2}\,|\det Z|\,(1-\mathbf1^Ta).
\]
Here \(1-\mathbf1^Ta>0\) automatically near the maximum. The noncore coefficients are \(-a_j/(1-\mathbf1^Ta)\) by the perpendicular barycentric equation, and the core coefficients stay positive. Thus the domain is the actual orthant \(a_j>0\), not an approximate collection of tangent constraints.

The core surface measure in these coordinates is
\[
 dL\,db\, D_\ell(x)^q(1-|b|^2)^{[(\ell-2)(\ell+1)+\ell q]/2}
                                \prod_{i=1}^{p}d\sigma_\ell(x_i).
\]
For verification apply [the affine Blaschke–Petkantschin formula (9) in the source](https://pub.ista.ac.at/~edels/Papers/2017-J-04-Poisson.pdf#page=8) in \(\mathbb R^k\) to thin radial bands around the unit sphere: the volume factor is \(D_\ell(x)^q(\sqrt{1-|b|^2})^{\ell q}\), and each in-plane radial factor is \((\sqrt{1-|b|^2})^{\ell-2}\), since \(d\sqrt{|b|^2+r^2}/dr=r/\sqrt{|b|^2+r^2}\). The formula is only used near \(b=0\) where this annular limit is smooth. The total \(dL\)-measure is \(\prod_{i=q+1}^k\sigma_i/\prod_{i=1}^\ell\sigma_i\), following the source normalization. Each noncore sphere contributes \((1-|y_j|^2)^{(q-2)/2}dy_j\,d\sigma_q(\eta_j)\); the change \(db=|\det Z|\,da\) has unit limiting Jacobian. At \(q=0\) these empty-coordinate identities mean simply product angular measure on the core.

Let \(R\) be the Gram matrix of \(\eta_1,\ldots,\eta_q\), and \(r_{ij}=R_{ij}\) for \(i<j\). Unnormalized product sphere measure pushed to the coordinates \(r_{ij}\) has continuous positive density \(\prod_{i=1}^q \sigma_i\) at zero. In fact at stage \(j\) project \(\eta_j\) on the orthonormalized span of its first \(j-1\) predecessors. Its marginal density is \(\sigma_{q-j+1}(1-|w|^2)^{(q-j-1)/2}\) in these \(j-1\) coordinates, by sphere slicing, and the map to its Gram entries has determinant \(\sqrt{\det R_{j-1}}\to1\). The first stage contributes \(\sigma_q\). The quadratic penalty in the noncore variables is determined by
\[
 \log|\det Z|=\tfrac12\log\det R+\tfrac12\sum_j\log(1-|y_j|^2)
  =-\tfrac12\sum_{i<j}r_{ij}^2-\tfrac12\sum_j|y_j|^2+
       O(|r|^3+|y|^4).
\]
Also \(\log(1-\mathbf1^Ta)=-\sum_j a_j+O(|a|^2)\), and \(\log(1-|Za|^2)=O(|a|^2)\). The saddle integration therefore uses \(a_j\) at scale \(1/m\), and the \(b_{\ell,q}=\ell q+q(q-1)/2\) real \(y,r\) variables at scale \(1/\sqrt m\). The one-sided exponential integrals contribute one per variable, the Gaussian factor \((2\pi)^{b_{\ell,q}/2}\).

For precision the core angular part uses \(D_\ell(x)^{m+q}\); its unique compact maximizer orbit and nondegenerate transverse quadratic penalty are proved in §3. Every sufficiently small coordinate neighborhood gives an upper bound by a constant times \(\exp[-c m(\sum a_j+|y|^2+|r|^2+\operatorname{dist}(x,\text{core orbit})^2)]\) times the maximal determinant power, by the displayed expansions. Outside such neighborhoods the compactness and strict characterization of §1 give exponential loss. Dominated convergence in the rescaled coordinates is consequently valid; orientation can be integrated first by the rotations' invariance and finite smooth charts. If \(U_i\) are independent uniform on \(S^{k-1}\), \(X_i\) independent uniform on \(S^{\ell-1}\), the conclusion for all patterns together is
\[
 \mathbb E[D(U)^m 1_q]
 \ \sim\
 \binom{k+1}{q}
 \frac{\sigma_\ell^{\ell+1}}{\sigma_k^{k+1}}\,
 \frac{\prod_{i=1}^k\sigma_i}{\prod_{i=1}^\ell\sigma_i}\,
 \frac{(2\pi)^{b_{\ell,q}/2}}{m^{q+b_{\ell,q}/2}}\,
 \mathbb E[D_\ell(X)^{m+q}].                                          \tag{2}
\]
All measure factors in (2) are the preceding Grassmann, angular Gram and sphere normalizations. In particular no unspecified Hessian constant is needed for an off-diagonal interval.

Equation (3) of the source simplifies upon putting \(D=k!\operatorname{Vol}\) to
\[
 C_{\ell,k}^n=\frac{n^{k-1}\sigma_k^{k+1}}{k(k+1)\prod_{i=1}^k\sigma_i}
 \left(\prod_{i=0}^{k-1}\frac{\sigma_{n-i}}{\sigma_n}\right)
 \mathbb E[D(U)^{n-k+1}1_q].                                          \tag{3}
\]
The product of ambient sphere-ratios is asymptotic to
\((n/(2\pi))^{k(k-1)/4}\) for fixed \(k\). In (2) \(m+q=n-\ell+1\), the same exponent as in the diagonal formula, whose core positivity restriction can be suppressed with exponentially small error by §1. The \(q\) and \(b_{\ell,q}\) powers cancel the additional powers of \(n\) in (3); explicitly \(k(k-1)-\ell(\ell-1)=2b_{\ell,q}\). The ratio to the diagonal is
\(\binom{k+1}{q}\ell(\ell+1)/(k(k+1))=\binom{k-1}{\ell-1}\).

## 3. Diagonal Hessian and constant

Write \(l=\ell\), \(p=l+1\), and take a regular reference simplex \(v_1,\ldots,v_p\), \(\sum v_i=0,\ \sum v_i v_i^T=(p/l)I\). A tangent vector to the product sphere has components \(\xi_i=A v_i+b\) uniquely, with \(v_i\cdot\xi_i=0\). Put \(H=(A+A^T)/2\). The equations give \(\operatorname{tr}H=0\) and \(b=T H=-(l/p)\sum_i(v_i^THv_i)v_i\). The skew part of \(A\) is exactly the orbit tangent, orthogonal to these symmetric coordinates. The product-sphere squared metric in the remaining directions is \(g(H)=(p/l)\|H\|_F^2+p|TH|^2\).

Let \(S=\sum_i(x_i-\bar x)(x_i-\bar x)^T\). The augmented determinant satisfies \(D_l(x)^2=p\det S\). At the regular simplex \(S=(p/l)I\), \(\operatorname{tr}S=p-|\sum_i x_i|^2/p\), and the first variation of \(S\) is \(2(p/l)H\). Thus the quadratic loss in \(\log(D_l/v_l)\) is
\[
 Q(H)=\|H\|_F^2+(l/2)|TH|^2,
\]
by expanding the trace and the second term of log determinant. On traceless symmetric matrices, \(TT^*=(l-1)I/l\): use \((v_i\cdot v_j)^2=1/l^2\) for distinct indices and \(\sum v_i=0\). For \(l\ge2\) the loss relative to the metric \(g\) consequently has eigenvalues \(1/2\) on an \(l\)-space and \(l/p\) on its complement in the transverse dimension \(h_l=(l-1)(l+2)/2\). It is nondegenerate. For \(l=1\) there are no transverse variables.

The orbit of labeled reference configurations is \(O(l)\) with metric \(p/l\) times the Frobenius metric, since \(\sum_i|A v_i|^2=(p/l)\|A\|_F^2\) for skew \(A\). Its area is \((p/l)^{l(l-1)/4}2^{l(l-1)/4}\prod_{i=1}^l\sigma_i\). To see the Frobenius formula, project \(O(l)\) to its first unit column; horizontal lifting multiplies lengths by \(\sqrt2\), the fiber is \(O(l-1)\) with the same metric, and \(O(1)\) consists of two points. Normal tubular integration then gives, for \(l\ge2\),
\[
 \mathbb E[D_l(X)^t]\sim
 \frac{(p/l)^{l(l-1)/4}2^{l(l-1)/4}\prod_{i=1}^l\sigma_i}{\sigma_l^{p}}\,
 \pi^{h_l/2}\,2^{l/2}(p/l)^{(h_l-l)/2}\,
 t^{-h_l/2} v_l^t .
\]
This follows by rescaling normal variables by \(1/\sqrt t\); ambient angular measure is product-sphere Riemannian volume, so the limiting density over the orbit is exactly its induced area. When \(l=1\) the moment is \(2^{t-1}\) directly. Substitute \(t=n-l+1\) into (3), and simplify:
the remaining power of \(n\) is \((l-1)/2\), the power of \(\pi\) is also \((l-1)/2\), and \(v_l^{1-l}\) reduces the remaining ratio to \(\sqrt l/p^{l/2}\) before division by \(l p\). This gives \(a_l\) in (1), including \(a_1=1/2\).