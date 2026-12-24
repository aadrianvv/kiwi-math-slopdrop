# Wang Open Problem 6: compact smooth common-center counterexamples in the plane

[Ruodu Wang, *Current open questions in complete mixability*, Probability Surveys 12 (2015), 1–20](https://doi.org/10.1214/14-PS250), [published PDF p. 15, Open Problem 6](https://sas.uwaterloo.ca/~wang/papers/2015Wang-PS.pdf#page=15), asks whether complete mixability of all proper (in the paper, “essential”) orthogonal projections forces complete mixability of the original law. The answer is negative already for four summands in the plane, even if the law has a smooth compactly supported density, every projected sum is zero, and the vector law also has mean zero. There are in addition counterexamples with a strictly positive real-analytic density on the whole plane and moments of every positive order. The separately proved 1-stable counterexamples give all indices by varying dimension, while the present example removes their infinite-mean and potentially differing-center qualifications.

## 1. A scalar mixing input

Write \(u(y)=1/2\) for the density of the uniform distribution \(U\) on \([-1,1]\). If \(G\) is **any** centered probability on this interval, then \((G+3U)/4\) is 4-completely mixable with center zero. This is the \(n=4\) instance of the uniform-reserve result of [Puccetti–B. Wang–R. Wang (2013), §3, Lemma 3.3 and Theorem 3.4](https://sas.uwaterloo.ca/~wang/papers/2013Puccetti-Wang-Wang-IME.pdf#page=4); here is a short alternative proof for the centered case.

For \(x\in[-1,1]\), the probability density \(q_x(y)=(1-xy)/2\) on \([-1,1]\) is monotone and has mean \(-x/3\). By [B. Wang–R. Wang (2011), Corollary 2.9](https://sas.uwaterloo.ca/~wang/papers/2011Wang-Wang-JMVA.pdf#page=13), it admits three copies with constant sum \(-x\), including at \(x=\pm1\). If \(G\) has finite support, first sample \(x\sim G\), then choose such a coupling of \(q_x\), and randomly permute the resulting zero-sum 4-tuple. Its common marginal is \((G+3U)/4\), since \(q_x\) depends affinely on \(x\) and \(\int x\,dG=0\). For general \(G\), replace its mass in each cell of intervals of mesh tending to zero by the mass at the cell's conditional barycenter. This preserves the mean and gives \(G_j\Rightarrow G\). Compactness of the laws on \([-1,1]^4\) and closedness of the zero-sum hyperplane give the stated limit, with no measurable choice of a continuum of couplings needed.

Let \(f(x)=(\pi\sqrt{1-x^2})^{-1}\) be arcsine density on \((-1,1)\). If \(h\) is real integrable with \(\int h=\int xh=0\) and \(|h|\le f/8\), then \(f+h\) is 4-completely mixable with center zero. Indeed \(f+8h\) is a centered probability density. Let \(Q\) be the law with density \((f+8h+3u)/4\), which is 4-completely mixable by the preceding input. The remaining density \(g=(7f-3u)/4\) is a nonnegative symmetric probability density since \(f\ge1/\pi\). It is 4-completely mixable by \((Y,-Y,Y',-Y')\). Choose between these two couplings with equal probabilities. The new marginal is
\[
\tfrac12 Q+\tfrac12 g(x)\,dx=(f+h)\,dx.
\]
Each coupling has sum zero.

## 2. The circle counterexample

Identify the plane with \(\mathbb C\) and let \(Z=e^{i\Theta}\), where \(\Theta\) has density \((1+\epsilon\cos(3\theta))/(2\pi)\) on \([0,2\pi)\), for \(\epsilon=1/8\). This law has mean zero, but is not invariant under \(z\mapsto-z\) (indeed \(\mathbb E Z^3=\epsilon/2>0\)). For projection onto the line at angle \(\phi\), the signed coordinate \(x=\cos(\Theta-\phi)\) has density
\[
 f(x)\bigl(1+\epsilon\cos(3\phi)\,T_3(x)\bigr),\qquad
 T_3(x)=\cos(3\arccos x)=4x^3-3x.
\]
This follows by summing over the two preimages \(\Theta-\phi=\pm\arccos x\). The perturbation \(h=\epsilon\cos(3\phi)T_3f\) has mass and first moment zero (Chebyshev orthogonality, or the global mean-zero calculation), and \(|h|\le f/8\). Section 1 proves zero-sum 4-mixability of every projection.

If four unit vectors \(z_1,z_2,z_3,z_4\) in the plane sum to zero, they form two antipodal pairs counting multiplicity. In fact if \(z_1+z_2=0\) the assertion is immediate. Otherwise the chord with prescribed midpoint \((z_1+z_2)/2\) is unique (it is perpendicular to the radius through that midpoint, including the degenerate point chord). Comparing \((z_1,z_2)\) and \((-z_3,-z_4)\) proves the claim. Thus the average empirical law of any such random tuple is centrally symmetric. It cannot be the law of \(Z\). Since the mean pins any possible constant sum to zero, the vector law is not 4-completely mixable.

## 3. Full-dimensional regular counterexamples

Let \(W\) have a radial, smooth probability density supported in the ball of radius \(\delta=10^{-3}\), independent of \(Z\). Set \(Z'=Z+W\). For each line, the projected law of \(W\) is symmetric and admits a zero-sum 4-coupling by reflection. Sum this independently with the zero-sum coupling of the projected law of \(Z\). This proves the projection property for \(Z'\). Its plane density is \(C^\infty\) and compactly supported, its mean is zero, and independence and radial symmetry give \(\mathbb E(Z')^3=\mathbb E Z^3=\epsilon/2\).

Here is an explicit obstruction, not just a small-noise compactness assertion. For any complex tuple \(z_1+\cdots+z_4=0\) with \(1-\delta\le |z_j|\le1+\delta\), Newton's identity gives \(\sum_j z_j^3=3\sum_{i<j<k}z_i z_j z_k=3(\prod_j z_j)\sum_j z_j^{-1}\). As \(\sum_j\bar z_j=0\), this implies
\[
 \left|\sum_j z_j^3\right|
 \le12(1+\delta)^4\max_{1-\delta\le r\le1+\delta}|r^{-1}-r|
 \le54\delta .
\]
The last inequality uses \(\delta\le1/10\), \((1+\delta)^4<3/2\) and \(|r^{-1}-r|\le3\delta\). Under a 4-coupling of the law of \(Z'\) the expectation of the sum of cubes would be \(2\epsilon=1/4>54\delta\), impossible.

Finally replace \(W\) by a centered isotropic Gaussian of covariance \(\delta^2 I\). The projected property is again preserved and the convolution density is strictly positive and real-analytic everywhere, with finite moments of every order. Sufficiently small \(\delta\) preserves nonmixability: if some sequence \(\delta_j\downarrow0\) instead had zero-sum couplings, the four marginals converge weakly to the circle law, so the couplings are tight in \((\mathbb R^2)^4\). A weak subsequential limit is supported on the closed zero-sum hyperplane and has the four circle marginals, contradicting Section 2.

The scalar monotone-density and uniform-reserve theorems cited above are prior. The new use is the contrast between a uniform relative neighborhood of arcsine scalar projections and antipodal-pair rigidity of vector 4-mixes on the circle, including the finite-moment/common-center and smooth regimes. The \(n=2\) finite-mean variant does not fail: each line projection symmetric about zero implies central symmetry of the vector law by Cramér–Wold, after subtracting its mean. No all-\(n\) finite-mean claim is made here.