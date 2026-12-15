# Facet monotonicity for random trace-one real positive matrices

Research manuscript. This is a different sampling family from the simplex. It asserts only facet and ridge monotonicity, not the whole \(f\)-vector in these higher-dimensional bodies.

**Theorem.** Fix \(m\ge3\), let
\[
 V=\operatorname{Sym}_m(\mathbb R),\quad D=m(m+1)/2,\quad d=D-1,
 \qquad K=\{A\succeq0:\operatorname{tr}A=1\}.
\]
For \(\alpha>-1\), independently sample \(A_1,A_2,\ldots\) with density proportional to \((\det A)^\alpha\) with respect to Euclidean volume in the trace-one hyperplane (the density is specified in its positive definite interior). Write \(P_n=\operatorname{conv}(A_1,\ldots,A_n)\). Then for every \(n\ge d+1\) the expected facet and ridge counts of \(P_n\) strictly increase from \(n\) to \(n+1\). This includes uniform sampling, \(\alpha=0\).

More generally the strict facet conclusion holds for the sum of a bounded nonnegative Borel facet weight on \(d\) positive definite matrices, invariant under permuting the matrices, under separate positive rescaling of each, and under a common invertible congruence \(X_i\mapsto G X_iG^\mathsf T\). Assume the weight is positive with positive probability on \(d\) independent samples; otherwise both sums vanish almost surely.

The monotonicity-in-sample-size question for face numbers is stated for uniform samples in general convex bodies or polytopes in [Beermann–Reitzner, §3](https://arxiv.org/pdf/1706.08342#page=2). The real positive-matrix body and its Hilbert–Schmidt measure are classical; see [Życzkowski–Sommers, §VII](https://arxiv.org/pdf/quant-ph/0302197), and the determinant-power/Gamma-cone normalization in [Faraut–Korányi, Chapter VII](https://academic.oup.com/book/54470/chapter-abstract/422569136). These concern the sampling law, not the consecutive-sample facet inequality. [Kabluchko–Thäle–Zaporozhets](https://arxiv.org/pdf/1805.01338#page=4) prove full vector monotonicity for rotational beta and beta-prime samples, not for the real trace-one positive-matrix bodies with \(m\ge3\). The excluded \(m=2\) trace section is a disk and its determinant powers are exactly beta laws. The argument below adapts the reciprocal-knot and one-dimensional cap steps of [the weighted simplex proof](../r562-random-polytope-simplex-faces/SIMPLEX-FACETS.md); the angular Jacobian in the noncommutative cone is essential.

## 1. Cone sampling and scalar marginals

Use on \(V\) the scalar product \(\langle X,Y\rangle=\operatorname{tr}(XY)\), and let \(X\) on the positive definite cone have Lebesgue density proportional to
\[
   e^{-\operatorname{tr}X}(\det X)^\alpha.
   \tag{1}
\]
This is integrable even for \(-1<\alpha<0\). Indeed, the Cholesky parametrization \(X=TT^\mathsf T\), with \(T\) lower triangular and \(T_{ii}>0\), has ordinary symmetric-entry Jacobian \(2^m\prod_{i=1}^m T_{ii}^{m+1-i}\). To see this, first use the top-left entry \(T_{11}^2\) and the rest of the first column \(T_{11}(T_{21},\ldots,T_{m1})\), giving \(2T_{11}^m\), then subtract the first-column outer product in the remaining block and induct. Euclidean Lebesgue differs by a fixed constant. The trace is \(\sum_{i\ge j}T_{ij}^2\), and the total power of \(T_{ii}\) is \(m+1-i+2\alpha>-1\). This proves finiteness.

Writing \(X=sA\) with \(s=\operatorname{tr}X>0\) and \(\operatorname{tr}A=1\) yields \(dX=m^{-1/2}s^{D-1}\,ds\,dA\): in an orthonormal basis of the trace-zero directions the \(A\)-coordinates are multiplied by \(s\), and the normal coordinate derivative is \(1/\sqrt m\). As \(\det(sA)=s^m\det A\), the shape density is exactly the one in the theorem. Thus we may sample independent matrices with law (1) and use their positive rays before normalization.

Set
\[
    g=\frac{m+1}{2},\qquad \gamma=g+\alpha>1 .
\]
For \(Z=\operatorname{diag}(z_1,\ldots,z_m)>0\), put \(P=\prod_j z_j\). The real linear map \(Y\mapsto Z^{1/2}YZ^{1/2}\) on all of \(V\) scales each diagonal line by \(z_i\) and each real symmetric off-diagonal line by \((z_i z_j)^{1/2}\); its determinant is \(P^g\). Its determinant multiplier on individual matrices is \(P\). Hence
\[
 \int_{Y\succ0} e^{-\operatorname{tr}(ZY)}(\det Y)^\alpha dY
   = C_\alpha\prod_j z_j^{-\gamma}.
   \tag{2}
\]
Taking the ratio for \(Z+\operatorname{diag}(s_j)\) and \(Z\) proves that the diagonal coordinates of the normalized density in (2) are independent gamma variables of shape \(\gamma\) and respective rates \(z_j\). This transform argument requires no integer Wishart degrees of freedom.

## 2. Reciprocal eigenvalue coordinates and the angular block

Fix \(d\) sampled cone matrices \(X_1,\ldots,X_d\). Almost surely they are linearly independent in \(V\) and their orthogonal complement is a line, spanned by an indefinite symmetric \(U\). Indefiniteness follows because pairing any nonzero positive semidefinite or negative semidefinite matrix with a positive definite matrix has strict sign. Its eigenvalues almost surely are all nonzero and distinct: determinant and discriminant of the cofactor normal are polynomials in the entries of the tuple, and neither is identically zero. In fact choose a nonsingular indefinite normal with simple eigenvalues. Its orthogonal hyperplane meets the cone of positive definite matrices, by taking a convex combination of two positive definite matrices with pairings of opposite signs; this nonempty relatively open part contains \(d\) linearly independent matrices. The corresponding cofactor normal has the required properties.

Test both orientations of the normal line. For an orientation use its unique positive rescaling with reciprocal eigenvalue range one. Order the corresponding frame by the knots \(0=c_1<c_2<\cdots<c_m=1\), with the largest reciprocal eigenvalue denoted by \(t\). Then, for an orthogonal frame \(O\),
\[
 U=O\,\operatorname{diag}\big((t-c_j)^{-1}\big)O^\mathsf T .
\]
The frame is determined up to column signs. On each region fix the sign groups \(N=\{j:c_j<t\}\), \(B_+=\{j:c_j>t\}\), let \(a=\max_{j\in N}c_j<t<b=\min_{j\in B_+}c_j\), and write
\[
 z_j=|t-c_j|,\quad \ell_j=\operatorname{sgn}(t-c_j),\quad
 J=\operatorname{diag}(\ell_j),\quad Z=\operatorname{diag}(z_j),\quad P(t)=\prod_j z_j .
\]
Both sign groups are nonempty. Let \(S=Z^{1/2}\) and parametrize
\[
       X_i=O S Y_i S O^\mathsf T,\qquad
       Y_i\succ0,\quad \operatorname{tr}(JY_i)=0.                     \tag{3}
\]
Use all symmetric entries of \(Y_i\) except \((1,1)\) as free row coordinates. These have length \(d\). The \(d\times d\) matrix of these row coordinates is denoted \(Y_{\widehat{11}}\). Work in any smooth local chart of the compact frame quotient \(O(m)/\{\operatorname{diag}(\pm1)\}\), with a local representative \(O\). The map is invertible onto the corresponding oriented data chart: recover the normal, \(t\), the knots and frame from the original tuple and then recover \(Y_i\) by congruence. In integrals we may partition just the frame quotient into a finite or countable measurable partition subordinate to such local charts. In particular no partition in \(t\) within \((a,b)\) is needed.

**Jacobian.** Up to a positive frame density and constant independent of \(t,Y\) and the knots, the absolute Jacobian in the \(d\) free row vectors, the interior knots, \(t\), and the frame is
\[
  P(t)^{g(d-1)}
  \left|\det Y_{\widehat{11}}\right|\prod_{j<k}|c_k-c_j|.
  \tag{4}
\]
To compute this, change each output differential to \(S^{-1} O^\mathsf T(dX_i)O S^{-1}\), releasing an overall \(P^{gd}\) in the original outputs. Replace the \((1,1)\) coordinate in each residual output by its pairing with \(J\), an output map of determinant \(\ell_1=1\) with the other entries held fixed. The free \(dY_i\) entries form an identity block in the retained coordinates and contribute zero to the new normal coordinates. It remains to take the determinant of the \(d\) normal outputs in the spectral parameters.

Let \(\Omega=O^\mathsf T dO\), a skew matrix whose independent upper entries are frame differential coordinates with a positive, \(t\)-independent absolute determinant in a local frame chart. The normal output for row \(i\) is
\[
 \sum_{j\ne1}\ell_j(Y_i)_{jj}\,d\log(z_j/z_1)
 +2\sum_{j<k}(Y_i)_{jk}
       \frac{\ell_j z_k-\ell_k z_j}{\sqrt{z_jz_k}}\Omega_{jk}.
 \tag{5}
\]
Indeed the derivative in \(S\) gives \(\sum_j\ell_j(Y_i)_{jj}\,d\log z_j\), allowed the ratio \(z_j/z_1\) by \(\operatorname{tr}(JY_i)=0\). Differentiating \(O\) gives the conjugated commutator \([\,\Omega,SY_iS\,]\); its normalized diagonal pair \((j,k)\) has the coefficient in (5). Thus (5) factors through \(Y_{\widehat{11}}\) and a diagonal scaling of the ratio differentials and angular differentials. The absolute Jacobian of the ratio block is \(1/P\): the \(m-2\) interior logarithmic ratios have separate derivatives \(-1/(t-c_j)\) in their own \(c_j\), and \(d\log((1-t)/t)/dt=-1/[t(1-t)]\). In the angular block, \(|\ell_jz_k-\ell_kz_j|=|c_j-c_k|\); the product of the denominators is \(P^{(m-1)/2}\). The ratio and angular blocks together give \(P^{-g}\) and the displayed knot Vandermonde, proving (4). This computation may use ordinary symmetric entries rather than an orthonormal basis; the fixed powers of \(\sqrt2\) only change the constant.

By (3), \(\operatorname{tr}X_i=\operatorname{tr}(ZY_i)\) has \(t\)-derivative \(\operatorname{tr}(JY_i)=0\); also \(\det X_i=P\det Y_i\). The row weight is \(t\)-invariant. By (4) the only \(t\)-factor of the \(d\) tuple densities, apart from the cap test, is \(P^{d\gamma-g}\). For a fresh \(X\) with law (1) set \(W(t)=\Pr(\langle U,X\rangle<0)\). The \(d\) normalized points form a facet iff all the remaining samples are on one strict side, and exactly one orientation contributes since \(n>d\). Hence, fixing the other chart variables and summing nonnegative contributions, the \(n\)-dependent integral is precisely
\[
   I_n=\binom nd\int_a^b P(t)^{d\gamma-g}(1-W(t))^{n-d}\,dt .
   \tag{6}
\]

## 3. Cap and order-statistic comparison

For an independent fresh row, apply the congruence in (3) without the hyperplane restriction. By (2), \(W(t)\) is the probability that \(D_0(y):=-\sum_j\ell_j y_j>0\) for independent gamma coordinates of shape \(\gamma\) and rates \(z_j\). Define
\[
   L(t)=P(t)^\gamma,\quad
   q(y)=\prod_{j=1}^m\frac{y_j^{\gamma-1}}{\Gamma(\gamma)},\quad
   F(t)=\frac{W(t)}{L(t)}
       =\int_{y>0,\,D_0(y)>0}q(y)e^{-\sum_j z_j y_j}\,dy .
   \tag{7}
\]
Since \(z'_j=\ell_j\), differentiation gives \(F'/F=\mathbb E[D_0\mid D_0>0]\) under that product law. Take \(j\) with \(c_j=b\) and condition on every other coordinate. Then \(D_0=y_j-r\). For \(r<0\) its mean is at least \(\gamma/z_j\); for \(r\ge0\) the conditional excess has density proportional to \(e^{-z_js}(s+r)^{\gamma-1}\) for \(s>0\). This is an increasing tilt of \(\operatorname{Exp}(z_j)\) so it has mean at least \(1/z_j\), by nonnegative covariance of increasing functions. In both cases,
\[
    F'/F\ \ge\ \frac1{b-t}.                                         \tag{8}
\]
All differentiation here is local on the open knot interval, with an exponential integrable bound. In particular, it does not differentiate the possibly singular matrix density at the matrix-cone boundary.

Let \(H_0=\{y>0:\sum_j\ell_jy_j=0\}\) and define
\[
 C_j=\int_{H_0}y_j q(y)e^{-\sum_h z_h y_h}\frac{d\mathcal H^{m-1}(y)}{\sqrt m}.
\]
These constants are finite, positive, and independent of \(t\). The sum \(C\) over either sign group is the same. Indeed on \(H_0\), \(\sum_{j\in N}y_j=\sum_{j\in B_+}y_j\) and the exponential is independent of \(t\). The positive-orthant divergence identity is
\[
 \partial_t\big[Lq(y)e^{-\sum z_hy_h}\big]
 =L\sum_j\frac{\ell_j}{z_j}
            \partial_{y_j}\big[y_j q(y)e^{-\sum z_hy_h}\big].
\]
Integrate over \(D_0>0\) in the positive orthant. The coordinate-face flux is zero, because the coordinate factor in its normal term is \(y_j^\gamma\); apply the divergence theorem first in bounded coordinate-truncated sets and then use locally uniform exponential decay and \(\gamma>1\) at the finite-coordinate faces. The outward unit normal along \(H_0\) is \(\ell/\sqrt m\). It follows that
\[
 \begin{split}
 W'&=L\sum_j C_j/z_j=(L/P)R,\\
 R&=\sum_{i\in B_+,\,j\in N}\frac{C_i C_j}{C}\,
       (c_i-c_j)\prod_{h\notin\{i,j\}}z_h .
 \end{split}                                                        \tag{9}
\]
For the second line use \(z_i+z_j=c_i-c_j\) across the two groups. The derivative is everywhere positive. The limits of \(W\) at \(a\) and \(b\) are zero and one, respectively: in the original oriented normal pairing the diagonal term of the unique corresponding knot tends to \(+\infty\) or \(-\infty\), almost surely with every fresh diagonal entry strictly positive.

For each positive term of \(P^{g-1}R\), the sum of the negative log-derivative contributions is bounded below by \(-[g|B_+|-1]/(b-t)\): the \(|B_+|\) factors of \(P^{g-1}\) on that side cost at most \((g-1)|B_+|\), and precisely \(|B_+|-1\) negative-side factors are retained in its term of \(R\). All positive-side derivatives are nonnegative. Consequently
\[
  (\log(P^{g-1}R))'\ \ge\ -\frac{g(m-1)-1}{b-t}
      = -\frac{D-g-1}{b-t}.                                             \tag{10}
\]

With \(w=W(t)\), equations (7) and (9) rewrite (6) as
\[
 I_n=\binom nd\int_0^1 w^{d-1}(1-w)^{n-d}\mathcal H(w)\,dw,\qquad
 \mathcal H(W(t))=\frac{F(t)^{-(d-1)}}{P(t)^{g-1}R(t)}.
 \tag{11}
\]
Indeed \(P^{d\gamma-g}/W'=L^{d-1}/(P^{g-1}R)\). The original integral is finite since \(d\gamma-g>0\) for \(m\ge3,\alpha>-1\) and \(0<P<1\). By (8) and (10),
\[
    \frac{d}{dt}\log\mathcal H(W(t))
       \le -\frac{(d-1)-(D-g-1)}{b-t}
       = -\frac{g-1}{b-t}<0 .
\]
The factor multiplying \(\mathcal H\) in (11) is \(1/d\) times the density of the \(d\)-th smallest of \(n\) independent uniform variables. Adding one variable can only reduce this order statistic and strictly reduces it with positive probability. Thus \(I_{n+1}>I_n\) for every fixed set of other admissible chart variables, with no limiting-\(n\) restriction.

The full weighted expectation follows by integration over the frames, knots, and \(Y\), with strictness whenever the weight is positive with positive probability on an independent tuple; the chart transformation and row density have strictly positive factors off the discarded null sets. Finally the normalized sample is in affine general position almost surely since its density is positive on the relatively open positive definite interior. Thus \(P_n\) is full-dimensional and simplicial. In a simplicial \(d\)-polytope every facet contains \(d\) ridges, and each ridge belongs to exactly two facets. Hence \(f_{d-2}(P_n)=(d/2)f_{d-1}(P_n)\) realization by realization, proving exactly the ridge conclusion without a lower-face assertion.
