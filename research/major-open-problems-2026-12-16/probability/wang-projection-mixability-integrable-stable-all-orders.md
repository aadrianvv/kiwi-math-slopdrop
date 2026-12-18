# Wang Open Problem 6 with a common mean: a planar integrable counterexample for each n≥3

For every integer \(n\ge3\) and every \(1<\alpha<2\), there is a centered \(\alpha\)-stable law on \(\mathbb R^2\) with a strictly positive real-analytic density whose every one-dimensional orthogonal projection is \(n\)-completely mixable with center zero, but which is not \(n\)-completely mixable. It has finite absolute moments of every order \(p<\alpha\). In particular this answers the finite-mean and common prescribed center versions of [Wang, *Current open questions in complete mixability*, Probab. Surv. 12 (2015), Open Problem 6, p. 15](https://sas.uwaterloo.ca/~wang/papers/2015Wang-PS.pdf#page=15) for every possible failure index: at \(n=2\), a finite-mean law with all its line projections 2-completely mixable must be centrally symmetric about its mean by Cramér–Wold, hence 2-completely mixable. The compactly supported smooth example for \(n=4\) is a separate stronger regularity result, and the \(\alpha=1\) center classification is a separate endpoint (arbitrary vector centers then matter).

## 1. Spectral criterion at \(1<\alpha<2\)

Normalize the angular measure \(\Lambda\) of a centered stable law so its Lévy measure is \(r^{-1-\alpha}\,dr\,d\Lambda(s)\), in polar coordinates \(rs\), \(s\) on the Euclidean unit sphere. Its characteristic exponent integrates \(e^{ir u\cdot s}-1-ir u\cdot s\) against that measure; the subtraction at all radii is allowed because \(\alpha>1\) and sets the mean to zero. This convention avoids any trigonometric scale constants.

For any finite list of centered \(\alpha\)-stable marginals in \(\mathbb R^d\) with angular measures \(\Lambda_i\), a constant-sum coupling (necessarily of sum zero) exists if and only if there is a finite nonnegative measure \(\eta\) on
\[
 B=\{(z_1,\ldots,z_n):\ \sum_i z_i=0,\ \sum_i\|z_i\|=1\}
\]
such that
\[
 \Lambda_i=\int_B \|z_i\|^\alpha\,\delta_{z_i/\|z_i\|}\,d\eta(z)
 \quad(1\le i\le n).
\tag{1}
\]
Zero blocks contribute zero. In particular a coupling can always be chosen jointly stable even if the original coupling did not have that property.

Sufficiency: give the joint vector its centered infinitely divisible law with Lévy measure \(r^{-1-\alpha}\,dr\,d\eta(z)\) at \(rz\). The joint sum is identically zero by the characteristic exponent, and changing variables to \(r\|z_i\|\) in the coordinate block gives exactly (1).

Necessity: suppose any zero-sum coupling \(Y\) exists, with no joint regular-variation assumption. Put \(M_R=R^\alpha\operatorname{Law}(Y/R)\) on the complement of the origin, measured with the block norm \(r(z)=\sum_i\|z_i\|\). The Lévy measures of the individual marginals are their exact tail limits \(R^\alpha\operatorname{Law}(Y_i/R)\), by [Hult–Lindskog (2006), Prop. 3.1](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/on-regular-variation-for-infinitely-divisible-random-vectors-and-additive-processes/6B0DEEADAE0FF78914E27D3DE70E4247). They give \(M_R\{r>A\}\le C A^{-\alpha}\) for \(RA\ge n\) by a union bound. Thus the averages
\[
 \overline M_T=\frac1T\int_0^T M_{e^s}\,ds
\]
have vaguely convergent subsequences on the punctured finite-dimensional space, all supported on the zero-sum hyperplane. For any fixed \(b>0\), \(M_{bR}(f)=b^\alpha M_R(f(\cdot/b))\); shifting the integration interval by \(\log b\) changes its average by \(O_{b,f}(T^{-1})\) for each compactly supported continuous test away from zero. Consequently the limit measure \(\nu\) is \(-\alpha\) homogeneous. Its polar form is \(r^{-1-\alpha}\,dr\,d\eta(z)\) with finite \(\eta\) on \(B\), by homogeneity and \(\eta(E)=\alpha\,\nu\{r>1,z/r\in E\}\). To project \(\nu\) onto a block, test a compactly supported continuous function of that block vanishing near zero, first inserting a continuous full-radius cutoff at \(A\). Removing the cutoff is uniform by the \(C A^{-\alpha}\) bound, since the test already vanishes near \(r=0\). This recovers the exact marginal Lévy limits. Polar substitution in each projection gives (1). In the homogeneous case we may symmetrize \(\eta\) by permutation of the blocks.

## 2. The scalar band

For a one-dimensional centered \(\alpha\)-stable law, write \(P,N>0\) for its positive and negative angular weights. It is \(n\)-completely mixable exactly when
\[
 (n-1)^{1-\alpha}\le P/N\le (n-1)^{\alpha-1}.
\tag{2}
\]
In any nonzero balanced scalar tuple, its positive and negative blocks have the same total magnitude \(S>0\). Their power sums have ratio at most \((n-1)^{\alpha-1}\) by \(\sum a_i^\alpha\le S^\alpha\) and \(\sum b_j^\alpha\ge k^{1-\alpha}S^\alpha\) with \(k\le n-1\). The reversed bound and (1) prove necessity. For sufficiency above ratio 1, take a tuple with one positive block of magnitude 1 and \(n-1\) negative magnitudes \(t_j\ge0\) summing to 1. Their power sum varies continuously between \((n-1)^{1-\alpha}\) and 1. Normalize the full block radius, symmetrize over its permutations, and multiply the measure by a common scalar to attain \(P,N\). Reverse all signs for ratios below 1.

## 3. Broken antipodality: all scalar tests survive but joint mixing fails

Choose \(R\) strictly between \((n-2)^{\alpha-1}\) and \((n-1)^{\alpha-1}\). For small positive \(\epsilon\) take the planar angular measure with weights \((R,1,1,1)\) at the four rays
\[
 s_1=e_1,\qquad s_2=-\cos\epsilon\,e_1+\sin\epsilon\,e_2,\qquad
 s_3=e_2,\qquad s_4=-e_2.
\]
Let \(X\) be the corresponding centered stable vector. For a unit vector \(u\), the two angular weights of \(u\cdot X\) are sums of the weights multiplied respectively by \((u\cdot s_j)_+^\alpha\) and \((-u\cdot s_j)_+^\alpha\). At \(\epsilon=0\) both are bounded away from zero uniformly on the unit circle, and their ratio lies in \([1/R,R]\): for example when \(u_1\ge0\) it is \((R|u_1|^\alpha+|u_2|^\alpha)/(|u_1|^\alpha+|u_2|^\alpha)\). Uniform continuity on the compact direction circle keeps every ratio strictly in (2) for \(\epsilon>0\) sufficiently small. Thus every line projection has a zero-sum coupling.

Suppose the vector law did too, and use (1). For \(\eta\)-almost every tuple every nonzero block lies on one of the four rays, because each coordinate spectral measure is supported there. For such a tuple let \(T_j\) be the sum of magnitudes on ray \(j\), and \(A_j\) the corresponding power sum. If \(T_1=0\), then \(A_1=0\). Otherwise balance gives
\[
 T_1=(\cos\epsilon)T_2>0,\qquad T_4=T_3+(\sin\epsilon)T_2>0.
\]
At least one block is on ray 1 and at least one on ray 4, so at most \(n-2\) blocks can be on ray 2. It follows pointwise that
\[
 A_1\le T_1^\alpha\le T_2^\alpha\le (n-2)^{\alpha-1}A_2.
\]
Integrating (1) over all coordinate blocks gives \(nR\le(n-2)^{\alpha-1}n\), a contradiction. The obstruction holds for every \(0<\epsilon<\pi/2\); only the scalar projection test needs a small \(\epsilon\).

Finally the characteristic function has modulus at most \(e^{-c\|u\|^\alpha}\) for some \(c>0\) because the support spans the plane. Fourier inversion therefore defines an entire extension of its real density (\(\alpha>1\)); all integrals converge locally uniformly for complex spatial variables. This analytic nonnegative density is not identically zero, and hence has an open dense positivity set. By strict stability it is the self-convolution of a rescaled copy of itself. For each \(x\), the two open dense positivity sets of the convolution factors in the integration variable intersect on a nonempty open set, proving strict positivity everywhere. The same stable tail bound as in §1 gives finite absolute \(p\)-moments for \(p<\alpha\). No finite second moment is claimed in this all-\(n\) stable construction.