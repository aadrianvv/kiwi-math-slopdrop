# Sharp eventual monotonicity of every expected face number in polytope sampling

17 December 2026. Research draft, independently proof-checked.

## 1. Statement and prior scope

Let \(d\ge 2\), let \(K\subset\mathbb R^d\) be any full-dimensional compact convex polytope, not necessarily simple or simplicial, and let \(P_n=\operatorname{conv}(X_1,\dots,X_n)\), where the \(X_i\) are iid uniform in \(K\) with respect to \(d\)-dimensional volume. For \(0\le j\le d-1\), write \(F_j(n)=\mathbb E f_j(P_n)\). Then \(F_j(n)\) has an asymptotic expansion to arbitrarily high inverse-power accuracy in rational powers of \(n^{-1}\) with polynomial coefficients in \(\log n\). Its leading term is the known
\[
  C_{d,j,K}(\log n)^{d-1},
  \qquad C_{d,j,K}=c_{d,j}\operatorname{flag}(K)>0.
\]
For the forward difference \(\Delta F(n)=F(n+1)-F(n)\), every fixed integer \(k\ge1\) satisfies
\[
 \Delta^k F_j(n)\sim (-1)^{k-1}(k-1)!(d-1)C_{d,j,K}
                   \frac{(\log n)^{d-2}}{n^k}.
 \tag{1}
\]
In particular all expected face numbers are strictly increasing beyond a sample size depending on \(K\). The threshold in the sign of a higher difference is allowed to depend on its order \(k\).

Reitzner, *The combinatorial structure of random polytopes*, Adv. Math. 191 (2005), 178–208, [DOI](https://doi.org/10.1016/j.aim.2004.03.006), supplies the leading constant and exponent for all \(j\) and for arbitrary full-dimensional polytopes. The exact positive all-\(j\) flag formulation is also stated in Bárány–Reitzner, *On the variance of random polytopes*, [p. 1987](https://www.renyi.hu/~barany/cikkek/121.pdf#page=2), and in Reitzner–Schütt–Werner, [equation (1.3)](https://link.springer.com/article/10.1007/s00454-022-00460-2). The flag count is the number of complete chains of nonempty proper faces of \(K\).

The original monotonicity question (see Devillers–Glisse–Goaoc–Moroz–Reitzner, [arXiv:1211.7020](https://arxiv.org/abs/1211.7020), §§1,3) asks about exact monotonicity with respect to sample size, not about inclusion of two parent bodies. Their Theorem 1 gives the planar all-sample-size answer, and their Theorem 2 and its proof give eventual monotonicity for facets (and thus ridges) under a positive-power asymptotic as in smooth positively curved bodies. That hypothesis does not apply to the logarithmic regime here. Aiger [arXiv:2612.05819](https://arxiv.org/abs/2612.05819), Theorem 1.1, gives all-sample-size monotonicity in dimension 3 for arbitrary convex \(K\), a strictly broader low-dimensional monotonicity statement. The conclusion here is eventual in all dimensions, and the higher-dimensional case concerns polytope parent bodies. It is not an all-sample-size proof in dimensions \(d\ge4\), does not assume that such an assertion follows from the expansion, and does not treat arbitrary nonsmooth convex bodies. The random points here are sampled from the **interior**, not the boundary.

## 2. A finite-angle mixture of ordinary vacancy moments

In the following representation the point law can be any volume-absolutely-continuous law on \(\mathbb R^d\). For a fixed face dimension \(j\), put \(q=d-j\). Fix \(j+1\) sample points \(A_0,\ldots,A_j\), which almost surely span a \(j\)-flat, and set
\[
 L=(\operatorname{span}\{A_i-A_0:1\le i\le j\})^\perp.
\]
The \(m=n-j-1\ge q\) remaining points \(B_i\) project to \(Y_i=\operatorname{proj}_L(B_i-A_0)\). Conditional on the anchors the \(Y_i\) are independent, with an absolutely continuous law on \(L\). Thus almost surely all groups of at most \(q\) \(Y_i\)'s are linearly independent. They span \(L\). Define the normal cone candidate
\[
 C=\{u\in L:\langle u,Y_i\rangle\le0\ \ (1\le i\le m)\}.
\]
It is pointed because the \(Y_i\) span. When \(0\) is outside their convex hull, strict separation makes \(C\) full-dimensional and the anchor simplex is a face. When \(0\) is in the interior, \(C=\{0\}\) and the anchors are not a face. The boundary case has probability zero: a supporting hyperplane through \(0\), followed by Carathéodory in that hyperplane, would put \(0\) in the convex hull of at most \(q\) of the \(Y_i\)'s. This contradicts their linear independence. The same argument applies if their convex hull has empty ambient interior.

Let \(v_r(C)\) denote the conic intrinsic volumes, computed in \(L\). By conic Gauss–Bonnet for non-subspaces and \(\sum_r v_r=1\), the indicator that the anchors form a face is
\[
 {\boldsymbol 1}_{\{\text{anchor face}\}} =
 2\sum_{\substack{1\le r\le q\\ r\text{ odd}}} v_r(C).
 \tag{2}
\]
This also holds if \(C=\{0\}\), when all the terms on the right vanish. The conic intrinsic volume \(v_r(C)\) is the sum over \(r\)-faces of internal angle times external angle, each measured in its own linear span. For these facts see Amelunxen–Lotz, [*Intrinsic Volumes of Polyhedral Cones: A Combinatorial Perspective*](https://link.springer.com/article/10.1007/s00454-017-9904-9), §2 and Corollary 4.4.

For each summand take \(s=q-r\). An \(r\)-face is defined by exactly \(s\) active inequalities: at a nonzero relative-interior point, at most \(q-1\) normals can be active, so they are independent; a small ball in their common equality subspace preserves all other strict inequalities and gives dimension \(q-\#\text{active}\). For an arbitrary set \(I\subset\{1,\ldots,m\}\) of \(s\) candidate active normals write
\[
 W_I=\operatorname{span}\{Y_i:i\in I\},\qquad
 L_I=L\cap W_I^\perp .
\]
The internal angle contributed by this set of constraints is the probability that uniform \(U\) on the unit sphere of \(L_I\) lies in \(C\). This is zero if the intersection \(C\cap L_I\) has dimension less than \(r\). Otherwise it is the internal angle of a unique \(r\)-face. Its external angle is
\[
 \omega_I=\mathbb P\{Z\in\operatorname{pos}(Y_i:i\in I)\mid A,(B_i)_{i\in I}\},
\]
where \(Z\) is uniform on the unit sphere of \(W_I\), drawn independently of \(U\) conditional on the listed points. For \(s=0\) set \(\omega_I=1\). The sign is positive hull of the outward normals: the halfspaces defining \(C\) are \(\langle u,Y_i\rangle\le0\). The standard normal-cone formula for linear inequalities follows, for example, by polarizing the tangent cone at a relative-interior point, where the inactive inequalities impose no tangent constraints. In dimension one the unit sphere is the two-point probability space with equal weights. These conventions also cover \(r=q\) and \(q=1\).

For \(U\in L_I\), its active inequalities are identically equalities; the other \(m-s\) inequalities hold with conditional probability \((1-v(U,A_0))^{m-s}\), where \(v(U,A_0)\) is the parent-law probability mass in the open halfspace \(\langle U,x-A_0\rangle>0\). Thus the expected conic-angle contribution from \(I\) is the moment of \((1-v)^{m-s}\) under the subprobability \(\mu_{j,r}\) obtained by weighting the law of \(v(U,A_0)\) by \(\omega_I\). This law only uses \(e=j+1+s\) iid points and the auxiliary sphere variables, so it is independent of \(n\); any \(I\) of the same cardinality gives the same law.

Almost surely \(P_n\) is full-dimensional and simplicial, so each \(j\)-face is counted by precisely one \((j+1)\)-subset of sample labels. Averaging (2) over the anchor labels and the active constraints now gives the exact positive representation
\[
 F_j(n)=2\binom n{j+1}
 \sum_{\substack{1\le r\le q\\ r\text{ odd}}}
 \binom{n-j-1}{q-r}
 \int_0^1(1-v)^{n-e}\,d\mu_{j,r}(v),
 \qquad e=j+1+q-r.
 \tag{3}
\]
For facets this specializes to the familiar two-side supporting-hyperplane vacancy calculation. Its use here is to reduce *all* face dimensions to a finite list of scalar vacancy moments without assuming random facets determine the \(f\)-vector.

## 3. Constructible sublevel masses for polytope sampling

Now use the uniform law in \(K\). In particular,
\[
 v(U,A_0)=\frac{|K\cap\{x:\langle U,x-A_0\rangle>0\}|}{|K|}.
\]
This is a semialgebraic function of the direction and offset. Indeed each vertex of a clipped polytope is an old vertex or a transverse intersection of the cutting plane with an old edge (when the plane contains an entire edge its endpoints suffice). The candidate vertices are given by fixed points and rational formulas, with semialgebraic tests for membership and denominators. There are finitely many resulting face types, distinguished by determinant signs and coincidences of vertex coordinates. On any such piece one can fix a pulling triangulation from a fixed order of the listed vertices. The volume is the sum of absolute determinants of the corresponding full-dimensional simplices divided by \(d!\), with the lower-dimensional case of volume zero. Replacing the open cap by its closure for this calculation has no effect on its \(d\)-volume.

All orthogonal projections and sphere sampling in (3) admit semialgebraic coordinates. Specifically, form ordered orthonormal bases for the anchor-span and its complement by Gram–Schmidt, extending by the first available standard coordinate vectors in a fixed order. Project the active \(B_i-A_0\), orthonormalize them in their order for \(W_I\), and complete again within \(L\) to obtain a basis of \(L_I\). The finite cases in which a projected vector vanishes are distinguished by rank tests; the degenerate configurations of the originally specified random vectors may be assigned arbitrary frame values on their null set. The frame coordinates are semialgebraic because they use arithmetic and positive square roots on a finite partition. In orthonormal coordinates on a sphere of dimension at least one, partition into charts by the first index of a largest-magnitude coordinate and its sign. Project off that coordinate and recover it as \(\pm\sqrt{1-\sum x_i^2}\). Normalized surface measure on a chart is a constant times \((1-\sum x_i^2)^{-1/2}dx\), bounded on that chart since the recovered coordinate has magnitude at least the reciprocal square root of the ambient dimension. Unit spheres of ambient dimension one are handled by the finite sum over two signs. For the external angle multiply by the indicator \(Z\in\operatorname{pos}(Y_i:i\in I)\), a semialgebraic test (existence of nonnegative coefficients in a linear system); for \(s=0\) there is no \(Z\).

Consequently \(G_{j,r}(z)=\mu_{j,r}([0,z])\), \(0<z<1\), is a finite sum of parameter integrals of bounded semialgebraic functions on bounded sets. It is crucial that the cap mass is subanalytic **before** testing \(v\le z\); no closure under arbitrary logarithmic level sets is being assumed. By Cluckers–Miller, [*Stability under integration of sums of products of real globally subanalytic functions and their logarithms*](https://arxiv.org/abs/0911.4373), Theorem 1.3, \(G_{j,r}\) is constructible, that is, a finite sum of products of globally subanalytic functions and logarithms of positive globally subanalytic functions. Here semialgebraic functions, including the indicators just used, are globally subanalytic. In our application \(0\le G_{j,r}\le1\).

## 4. Expanding the moments and taking discrete differences

By the one-variable Puiseux theorem for globally subanalytic functions, a nonzero such function near \(z=0^+\) is a rational power of \(z\) times an analytic unit in \(z^{1/M}\) for some positive integer \(M\). For a positive function its logarithm is a rational multiple of \(\log z\) plus an analytic function of \(z^{1/M}\). Thus each \(G_{j,r}\), on a sufficiently small one-sided neighborhood of zero, is a finite sum of terms of the form \(z^{a}(\log z)^b A(z^{1/M})\), with \(a\) rational, \(b\) a nonnegative integer and \(A\) analytic at zero. Using a common denominator and grouping coefficients shows that no nonzero term at a negative power can survive, by boundedness. For every \(R>0\) we can therefore write \(G_{j,r}\) as a finite sum of \(z^\lambda(\log z)^b\) with \(\lambda\ge0\), plus \(O(z^R)\) as \(z\downarrow0\). To get this exact error exponent simply retain any terms at order \(R\) with logs and truncate an analytic series sufficiently far past \(R\).

For \(n>e\), Fubini applied to \((1-v)^{n-e}=(n-e)\int_v^1(1-z)^{n-e-1}\,dz\) gives
\[
 \int_0^1 (1-v)^{n-e}\,d\mu_{j,r}(v)
 = (n-e)\int_0^1 (1-z)^{n-e-1}G_{j,r}(z)\,dz .
\]
For a fixed small positive \(z_0\), the contribution from \(z\ge z_0\) is exponentially small. The same is true for the tails of the finitely many truncated monomial-log terms, so their integrals can be put on \([0,1]\). Each resulting moment is
\[
 (n-e)\,\partial_\lambda^b B(\lambda+1,n-e),\qquad
 B(\lambda+1,n-e)
 =\frac{\Gamma(\lambda+1)\Gamma(n-e)}{\Gamma(n-e+\lambda+1)} .
\]
Stirling's gamma-ratio expansion on a small complex neighborhood of fixed \(\lambda\ge0\) gives \(n^{-\lambda-1}\) times a series in integer powers of \(1/n\), with holomorphic coefficients and uniform remainder after factoring out \(n^{-\lambda-1}\). Cauchy's formula allows fixed \(\lambda\)-derivatives of the latter remainder; differentiating the prefactor supplies the powers of \(\log n\). The error from \(O(z^R)\) contributes \(O(n^{-R})\) after multiplying by \(n-e\). Since the binomial prefactor of this term of (3) is a polynomial of degree \(e\), taking \(R\) arbitrarily large proves the asserted all-orders expansion; the rational powers have a common finite denominator and only finitely many occur above any specified inverse-power cutoff.

Apply the known leading equivalence in §1. All powers \(n^\alpha\) with \(\alpha>0\) must have identically zero log coefficients, and at power \(n^0\) the polynomial has degree exactly \(d-1\) and leading coefficient \(C_{d,j,K}\). Fix \(k\) and truncate the computed finite-term expansion with a remainder \(O(n^{-k-1})\). Its \(k\)-fold forward difference is also \(O(n^{-k-1})\) (bounded linear combination of \(k+1\) adjacent remainders). Each explicit \(n^{-\alpha}p(\log n)\) term with \(\alpha>0\) has a \(k\)th derivative \(O(n^{-k-\alpha}(1+\log n)^{\deg p})\); its finite difference obeys the same bound by integrating that derivative over \([0,1]^k\) at \(n+t_1+\cdots+t_k\). The polynomial at power \(n^0\) has \(k\)th derivative asymptotic to
\[
 C_{d,j,K}(d-1)(-1)^{k-1}(k-1)!\, n^{-k}(\log n)^{d-2}.
\]
Indeed the first derivative of the leading logarithmic monomial gives its top surviving log power, and in subsequent derivatives the top log power comes from differentiating the inverse powers of \(n\). This asymptotic is uniform for bounded shifts of \(n\) and hence also holds for the finite difference. This proves (1). The all-orders control, rather than formally differentiating a leading \(1+o(1)\) equivalent, is what yields the sign in the logarithmic regime.
