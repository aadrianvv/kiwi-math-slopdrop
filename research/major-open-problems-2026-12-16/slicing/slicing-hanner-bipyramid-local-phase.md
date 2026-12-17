# Local slicing phase transition for cube bipyramids: positive branch \(2\le p\le6\)

Research manuscript, 17 December 2026. This complements the audited [instability checkpoint](slicing-hanner-bipyramid-instability.md) for \(p\ge7\). The underlying Hanner polytope in dimension \(p+1\) is
\[
 K=\{(x,z)\in\mathbb R^p\times\mathbb R: |x_i|+|z|\le1\text{ for all }i\};
\]
it is the \(\ell_1\)-sum of a cube and interval. The \(p=2\) instance is linearly a 3-cross and covered by the published products-of-crosses theorem; the new positive range \(3\le p\le6\) is outside that family. Nothing here proves the sharp global cube bound.

**Theorem.** For \(2\le p\le6\), \(K\) is a strict local maximizer of the isotropic constant among all origin-symmetric convex bodies, modulo linear equivalence. In all \(p\ge2\), the full facet-plane second differential has no unexpected null directions: every normalized horizontal mode is strictly negative, while the vertical mode has the sign in the instability checkpoint. Thus the threshold \(p=7\) is exact in this Hanner family.

Let \(F(B)=2(p+1)\log L_B\). At \(K\) the covariance is diagonal, with horizontal value \(c_x=(p+1)/[3(p+3)]\), vertical value \(c_z=2/[(p+2)(p+3)]\), and volume \(V_K=2^{p+1}/(p+1)\). Use
\(q(x,z)=|x|^2/c_x+z^2/c_z-(p+3)\).

## 1. Exact linear normalization and separation of quadratic modes

The \(4p\) facet normals are \(s e_i+\eta e_z\) for \(1\le i\le p\) and \(s,\eta\in\{\pm1\}\). Pairing opposite normals, any nearby motion has coefficients
\(s(e_i+A_i)+\eta(e_z+B_i)\): the two odd sign functions \(s,\eta\) span all functions odd under simultaneous sign reversal. Use the near-identity linear coordinate map with first \(p\) rows \(e_i+A_i\) and last row \(e_z+\bar B\), \(\bar B=p^{-1}\sum B_i\). The normalized normals are exactly \(s e_i+\eta(e_z+b_i)\), where \(\sum_i b_i=0\). Thus paths in the normalized slice are
\[
 K_t=\{ |x_i|+|z+t\, b_i\cdot(x,z)|\le1\ \text{for all }i\},
 \quad\sum_i b_i=0.
 \tag{2}
\]
The reference body has all first plane derivatives zero by the facet affine test (instability checkpoint §1). The gradient has a first-order expansion and hence a genuine second differential on this slice: use the general moving affine facet-domain expansion established in [products of crosses, §3](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/slicing/slicing-cross-products.md#3-nonsingular-moving-plane-hessian-modulo-linear-equivalence). Only true ridge-adjacent inequalities contribute to first variations of facet integrals; inequalities meeting in codimension at least two in the facet and joint strips of two ridge constraints have volume \(O(\epsilon^2)\). They indeed have this codimension in any facet polytope. Thus computations on the separated modes give the full Hessian, not just individual line tests.

A sign flip in \(z\) changes the sign of every horizontal component \(b_{i,j}\) and preserves the vertical components; a flip in coordinate \(x_j\) changes the horizontal column \(j\) only. Hence sign invariance splits the Hessian orthogonally into the vertical block and a separate horizontal block for each target \(j\). The vertical block is already computed in the instability checkpoint: for \(b_i=a_i e_z,\sum a_i=0\) its scalar coefficient on \(S=\sum a_i^2\) has numerator \(2(p^3-3p^2-22p-12)\) over positive denominator \(p(p-1)(p+1)(p+2)^2\). It is strictly negative for \(2\le p\le6\).

## 2. Horizontal quadratic form

Fix the target \(j\), put \(b_i=u_i e_j,\sum u_i=0\), \(A=u_j\), \(S=\sum u_i^2\). The exact quadratic form is
\[
 Q_{\rm hor}
 =-\frac{9p+11}{15}S+
 \left(\frac{28}{15}-\frac{4(p+1)}{3(p+2)}-\frac{2(p+3)}5\right)A^2<0
 \tag{3}
\]
if \(S>0\). Here is the moment computation, including the sign-switch wedge term.

**Formal bulk.** In the half \(z=\eta \xi,\ \eta=\pm1,\ 0\le\xi\le1\), replace \(|z+t u_i x_j|\) by \(\eta(z+t u_i x_j)\), forming a containing formal half. Let \(s=\operatorname{sign}x_j,\ f=1-\xi,\ \lambda=t\eta s\), put \(x_j=s f\theta/(1+\lambda A)\) with \(0\le\theta\le1\). The other coordinates range independently in centered intervals of half-width \(f(1-\lambda u_i\theta/(1+\lambda A))\), positive for small \(t\). Relative to the density \(f^p\,d\xi\,d\theta\), the factor of the volume is
\[
 W=(1+\lambda A)^{-1}\prod_{i\ne j}(1-\lambda u_i\theta/(1+\lambda A))
 =1+\lambda A(\theta-1)+\lambda^2\{A^2(1-2\theta)+(A^2-S/2)\theta^2\}+O(t^3).
\]
This expansion is uniform in \(\xi,\theta\) and both signs. Integrate signs and \(\theta\); the bulk \(V''/V\) and \(M_z''/M_z\) both equal \((2A^2-S)/3\). For \(M_j''/M_j\), instead multiply \(W\) by the normalized \(\theta^2/(1+\lambda A)^2\) factor, and integrate; this gives \(36A^2/5-3S/5\). For \(i\ne j\) multiply by \((1-\lambda u_i\theta/(1+\lambda A))^2\), from the second moment of that interval. The respective ratios are \(2(A^2-S/2+u_i^2+4Au_i)/3\); summing uses \(\sum_{i\ne j}u_i=-A\). Thus the bulk trace of normalized \(M''\) minus \((p+3)V''/V\) is \(28A^2/15+16S/15\).

All first moment-matrix derivatives vanish except the mixed \(j,z\) entries and \(V'=0\) by signs. The mixed derivative divided by \(V_K\) is
\[
 -\frac{2A}{3}\cdot\frac{p+1}{(p+2)(p+3)}.
\]
Indeed the first mixed integrand factor from \(W x_j z\) reads \(\lambda A(\theta-2)\theta\) times \(\eta s\,\xi f\), so \(\eta s\lambda=t\), the \(\theta\) integral is \(-2/3\), and the \(\xi f\) average under normalized \(f^p\) is the displayed ratio. The logdet squared-first correction subtracts the square of the mixed derivative twice, normalized by \(c_xc_z\), giving \(4(p+1)A^2/[3(p+2)]\).

**True-minus-formal ridge strips.** If a point of the formal half fails a true inequality at coordinate \(i\), necessarily \(|z|=O(t)\) and \(\big||x_i|-1\big|=O(t)\). Overlap of two different failed coordinates has volume \(O(t^3)\), since both corresponding coordinates and \(z\) lie in those strips, and all variables are bounded. At the ridge \(z=0,x_i=\sigma_i\), let \(y\) be the remaining point in the \((p-1)\)-cube, including \(y_i=\sigma_i\). On the strip use \(\xi=|z|\) and the slack \(\rho\) in that coordinate's formal inequality as transversal coordinates; their Jacobian tends uniformly to one (if \(i=j\) the normal coefficient is \(1+O(t)\)). The additional true exclusion is
\[
 0\le\rho<-2(\xi+t\eta u_i y_j)+O(t^2).
\]
Away from \(O(t)\) neighborhoods of the other ridge boundaries the remaining coordinates range freely in the reference cube up to \(O(t)\) limits, errors of volume \(O(t^3)\). The triangular cross-section in \((\xi,\rho)\) therefore has area \(t^2(-\eta u_i y_j)_+^2+O(t^3)\). Summing both halves gives \(t^2u_i^2 y_j^2\), and the two face signs multiply the transverse cube area \(2^{p-1}\) by two. Both moment and volume first derivatives are unchanged by this purely second-order strip. The contribution removed from the trace-minus-volume second derivative is consequently
\[
 (p+1)\sum_i u_i^2 E_{\text{ridge }i}(q\,y_j^2).
\]
On that cube \(q\) has mean \((p+3)/(p+1)\) since one square is fixed to 1 and the rest have mean \(1/3\). If \(i=j\), \(y_j^2=1\); if \(i\ne j\), use \(\operatorname{Var}(y_j^2)=4/45\) and \(c_x\) to obtain \(E(q y_j^2)=3(p+3)/[5(p+1)]\). The removed second coefficient is therefore \((p+3)(3S/5+2A^2/5)\). Combining both bulk terms with this subtraction proves (3). Its \(A^2\) coefficient is already negative after omitting the negative middle term, for all \(p\ge2\), since \(28/15-2(p+3)/5=(10-6p)/15<0\).

Thus in the slice the negative definite Hessian gives \(F(P)\le F(K)-c\epsilon^2\) for all sufficiently nearby normalized plane polytopes in \(2\le p\le6\), with \(\epsilon\) the maximum size of their coefficient departures. Equality forces the normalized polytope equal to the reference \(K\).

## 3. Proper facet faces have strictly positive convex weights

The full-facet strict convex covariance (zero only for affine functions) is in the instability checkpoint §1. It holds also for nonnegative **integrable** convex functions on the facet interior by the same integration-by-parts identities: contract toward a fixed interior point and smooth, use domination by the function plus its central value, and use nonnegative Hessian measures on compact subsets for strictness. For the conditional-fibre characterization of equality, the measures test every compact interior patch; hence all horizontal y-slice Hessians and radial second derivatives vanish there, yielding the same affine characterization.

On a proper face of the facet \(x_1+z=1\) contained in the base \(z=0\), at least \(j=1\) prescribed signed coordinates have modulus 1, the remaining coordinates form a box, and the average weight is
\((p+3)((p+2j)/(p+1)-1)>0\).
The remaining centered box term integrates nonnegatively against convex functions by interval twice-IBP.

The other proper faces are the apex, or joins of the apex with a proper face of that base. The apex has positive \(q\). On a join, at least \(j=2\) signed horizontal coordinates equal \(1-z\); condition on \(z\), the remaining factors form the box \([-(1-z),1-z]\). The mean weight divided by \(p+3\) is \(A_0 z^2+B_0(1-z)^2-1\) with \(A_0=(p+2)/2\), \(B_0=(p+2j)/(p+1)\). It is strictly positive everywhere for \(p>2\), since \((A_0-1)(B_0-1)\ge3p/[2(p+1)]>1\). For \(p=2,j=2\) it is nonnegative and zero at just one interior point, still positive against any nonzero nonnegative integrable density on that positive-dimensional face. The centered conditional box term again integrates nonnegatively by interval IBP. Thus every proper face has strictly positive integral against a nonzero nonnegative integrable convex density, in the exact sense required by the moving-domain lemma.

## 4. Arbitrary nearby symmetric bodies

Apply [products of crosses §2 moving-domain lemma and §4 envelope argument](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/slicing/slicing-cross-products.md#2-a-robust-moving-domain-lemma), which are general for a reference polytope with the full-facet and proper-face convex weights just verified. For clarity the inputs here are: one supporting gauge plane at an interior contact on each original facet, paired antipodally; envelope \(P\) with normalized motions (2); every ridge of a domain facet corresponds to exactly one other facet plane and all remaining inequalities meet in codimension at least two within that facet. The true body is contained in its envelope and touches each new facet at an interior-near point. With \(g=\|\cdot\|_B-1\), \(\eta=\sup_{\partial P} g=o(1)\), normalized cone measure \(\pi_P\), \(D=E_{\pi_P}g\), the lemma gives \(E_{\pi_P}q_Pg\ge cD-C\epsilon^2\eta\) in the moving facets. Here \(q_P(x)=x^\top\operatorname{Cov}(P)^{-1}x-(p+3)\) converges uniformly to \(q\), and the facet cone densities are constants bounded above and below on each facet. Radial integration gives exactly \(F(B)-F(P)=-nE_{\pi_P}q_Pg+O(\eta D)\), \(n=p+1\), with relative errors for arbitrarily thin caps. Together with the negative normalized plane Hessian this implies \(F(B)\le F(K)-c_1\epsilon^2-c_2D\) nearby. Equality forces the normalized bodies equal.

Boundary: no claim for general Hanner local-max classification, and no global slicing upper bound. This family has an exact dimension transition. Targeted priority checks found Hanner extremality for the Mahler volume product (a different functional) and necessary conditions for local slicing maxima, but not this phase transition. Priority remains provisional.

**Strict scope check.** For p≥3, the bipyramid has 2^p+2≡2 (mod 4) vertices, whereas any product of two or more positive-dimensional crosses has a vertex count divisible by 4. A single cross in dimension p+1 has only 2(p+1) vertices. Consequently these are outside the earlier product theorem, independent of coordinate changes.
