# Arbitrary-variable overloaded-subspace obstruction for n+2 Fröberg specializations

**Theorem.** Fix \(n\ge2\) and \(1\le p<n\). Let \(f_m\) be the density of a sum of \(m\) independent uniforms on \([0,1]\). Write \(\lambda_n\) for the unique change from positive to negative of \(f_{n+2}''\) on the left half of its support. If
\[
                        (p+1)/2<\lambda_n,
\]
then for all sufficiently large \(d\), any tuple of \(n+2\) forms of degree \(d\) with \(p+1\) of the forms in a common \(p\)-variable linear subalgebra has Hilbert-function excess \(\Omega(d^{n-1})\) in both Fröberg-critical degrees. All other generators are unrestricted. The statement holds **over every field**, relative to the usual characteristic-zero predicted series. A generator change can equivalently expose \(p+1\) linearly independent confined forms from the generator span. Both \(n,p\) are fixed before \(d\to\infty\).

The threshold can be read from an explicit spline and satisfies
\[
 \lambda_n=\frac{n+2}{2}-\sqrt{\frac{n+2}{12}}+o(\sqrt n).
\]
In particular for each \(\epsilon>0\), for large \(n\) the obstruction applies whenever \(p\le n-(1/\sqrt3+\epsilon)\sqrt n\). It applies to all proper overloaded subspaces through \(n=9\): \(P_n(n/2)>0\) for \(2\le n\le9\), where \(P_n\) is the explicit finite sum below. Starting at \(n=10\) the near-hyperplane condition is not automatic. This is a restriction on constructions, not on unrestricted generic tuples; no priority assertion for the spline facts.

## 1. Spline sign and the first coefficient

The density \(f_m\) is symmetric, positive in the interior, and strictly increasing on \((0,m/2)\) for \(m\ge2\). The triangle \(f_2\) starts the induction, and \(f_m'(x)=f_{m-1}(x)-f_{m-1}(x-1)>0\) on the left by distance to the previous center and the support rule. For \(m=3\), \(f_3''\) is positive, negative, positive successively on the three unit intervals. For \(m\ge4\), the previous first derivative is positive on the left half, strictly increasing up to its left inflection \(a\), and then strictly decreasing to zero at \(b=(m-1)/2\). Now
\[
                     f_m''(x)=f_{m-1}'(x)-f_{m-1}'(x-1).
\]
On \(0<x\le a\) this is positive (use the value zero before the support). On \(a+1\le x\le b\), if that interval exists, it is negative. In the intermediate interval \(a<x<\min(a+1,b)\), the first term is strictly decreasing and the second nondecreasing. Their difference really passes through zero: positive at \(a\), negative at \(a+1\) if \(a+1\le b\), and negative at \(b\) otherwise. For \(b\le x\le m/2\) the first term is nonpositive and the second positive. Thus there is exactly one left crossing for \(m\ge4\), and it is strictly before \((m-1)/2\). In particular \(\lambda_n<(n+1)/2\) for every \(n\ge2\).

The standardized signed coefficient \(d^{-(n-1)}[z^{\lfloor yd\rfloor}] (1-z^d)^{n+2}/(1-z)^n\) converges uniformly on bounded intervals to
\[
 \frac{P_n(y)}{(n-1)!},\qquad
 P_n(y)=\sum_{j=0}^{n+2}(-1)^j\binom{n+2}{j}(y-j)_+^{n-1}
       =(n-1)! f_{n+2}''(y).
\]
This follows either by twice differentiating the cardinal-spline formula or by convolving the unit-interval indicators and taking the double finite difference. Degrees before \(d\) are automatically positive, and the limiting second derivative is positive on \((0,1]\). Its strictly positive/negative intervals around \(\lambda_n\) therefore show that the first signed nonpositive index \(T\) obeys \(T/d\to\lambda_n\). The two critical signed coefficient sizes are \(O(d^{n-2})\) by the binomial first-difference bound.

For an exact small-\(n\) or other fixed-\(p\) check, evaluate the integer
\[
 \sum_{0\le j\le(p+1)/2}(-1)^j\binom{n+2}{j}(p+1-2j)^{n-1}.
\]
It is positive exactly when \((p+1)/2<\lambda_n\) in the allowed range \(p<n\), including the exact equality behavior of the criterion.

## 2. Transfer and arbitrary characteristic

Normalize the confined linear subspace by coordinates. The generic first \(p\) confined forms form a complete intersection, with Hilbert series \(R_p=(1+z+\cdots+z^{d-1})^p\). In characteristic zero, the monomial specialization has [strong Lefschetz](https://doi.org/10.1137/0601021), so multiplication by the \(d\)th power of a Lefschetz linear form has maximal possible ranks. Maximal rank is open, proving that the generic first \(p+1\) Hilbert series is \(A_p=[(1-z^d)R_p]_+\). After adjoining the other \(q=n-p\) variables, a regular sequence of \(q\) degree-\(d\) forms exists (take the pure powers in those new variables); thus generic such forms are regular and the next quotient has series \(A_p R_q\). For the final form, multiplication cannot have rank larger than its source, so the final Hilbert function is bounded below by the relevant coefficient of \((1-z^d)A_pR_q\). The correction at \(t=T-1,T\) is
\[
 \Delta_d(t)=\sum_j \delta_j\{R_q(t-j)-R_q(t-j-d)\},\qquad
 \delta_j=\max(0,R_p(j-d)-R_p(j)).
\]
By symmetry and unimodality \(\delta_j>0\) only for \(j>(p(d-1)+d)/2\). The strict upper bound \(\lambda_n<(n+1)/2\) thus places both arguments of \(R_q\) on its increasing side (including zeros below support); there is no cancellation. On a closed interval with positive length inside \(((p+1)/2,\min(\lambda_n,p+1))\), the two normalized factors are uniformly bounded below by the corresponding positive differences of the \(p\)- and \(q\)-uniform densities, as in the six-variable proof. The \(p=1\) or \(q=1\) factors use the exact coefficients of a single uniform box. This yields \(\Delta_d(t)=\Omega(d^{n-1})\), dominating the \(O(d^{n-2})\) signed critical values.

For arbitrary characteristic, write the entries of the **full** \((n+2)\)-generator degree-\(t\) multiplication matrix in the ordinary monomial bases with distinct integral indeterminates for every admissible coefficient. All minors above the characteristic-zero rank ceiling vanish identically as polynomials with integer coefficients, because they vanish on a dense open over \(\overline{\mathbf Q}\). Therefore the same ceiling holds after any field specialization, including when the pure-power SLP used to derive it would fail in that characteristic. The same argument applies to the distinct two degrees. There is no need to reason about the Hilbert function of the confined block directly in positive characteristic.

The dimension computation also gives a mixed-degree criterion. If the \(p+1\) confined degrees are \(b_1,\ldots,b_p,a\), the \(q\) regular-added degrees are \(e_1,\ldots,e_q\), and the final unconstrained form has degree \(c\), use \(R_{\mathbf b}=\prod_{i=1}^p(1+\dots+z^{b_i-1})\), \(R_{\mathbf e}\) similarly, and \(\delta_j=\max(0,R_{\mathbf b}(j-a)-R_{\mathbf b}(j))\). The signed expected coefficient is a lower bound with the explicit additive correction \(\sum_j\delta_j(R_{\mathbf e}(t-j)-R_{\mathbf e}(t-j-c))\). All summands are nonnegative if \(2t\le\sum_i(b_i-1)+a+\sum_i(e_i-1)\). A strictly positive correction at a positive predicted coefficient before truncation obstructs the specialization; after truncation compare the corrected bound to zero. This statement remains numerical and does not assume any mixed-degree Fröberg theorem.

## 3. Large-n inflection asymptotic

Let \(m=n+2\), \(\sigma=\sqrt{m/12}\), and \(g_m(z)=\sigma f_m(m/2+\sigma z)\). Its characteristic function is \(\operatorname{sinc}(t/(2\sigma))^m\) with \(\operatorname{sinc}(v)=\sin(v)/v\). The second derivatives of these standardized densities converge uniformly to the second derivative of the standard normal density. Indeed this follows by Fourier inversion from weighted \(L^1\) convergence with weight \(t^2\). On \(|t|\le2\sigma\), \(|\operatorname{sinc}(t/(2\sigma))|^m\le e^{-C t^2}\) for an absolute \(C>0\), by the Taylor expansion near zero and a compact-interval bound away from zero, and pointwise it tends to \(e^{-t^2/2}\). On \(|t|>2\sigma\) change variables to \(v=t/(2\sigma)\). The part \(1<|v|\le2\) is bounded by \(O(\sigma^3\rho^m)\) for \(\rho<1\). The part \(|v|>2\) is bounded by \(O(\sigma^3\,2^{3-m}/(m-3))\) since \(|\operatorname{sinc}v|\le1/|v|\). The Gaussian tail vanishes too. The limiting second derivative changes sign from positive to negative at \(z=-1\); testing on either side and using the uniqueness in §1 gives \((\lambda_n-m/2)/\sigma\to-1\).

