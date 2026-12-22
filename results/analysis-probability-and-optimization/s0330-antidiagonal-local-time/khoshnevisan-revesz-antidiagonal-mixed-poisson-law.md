# Antidiagonal zeros have parity-split Cox limits and a sharp liminf

This companion concerns [Khoshnevisan–Révész 2010, *Zeros of a two-parameter random walk*, §4, equations (4.2)–(4.4), author-final PDF p. 17](https://www.math.utah.edu/~davar/PPT/ZERO2PARWALK/Version8.pdf#page=17). Let \(D_n^\circ=\sum_{1\le i<n}{\bf1}_{\{S(i,n-i)=0\}}\), excluding the axis endpoint of the printed sum. The paper's displayed (4.3) claims almost-sure liminf zero. Its preceding first-moment value for even \(n\) omits a factor of two even on this interior convention, so its written Fatou argument does not give that assertion. The actual liminf zero is established below. The [maximum-exponent theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/khoshnevisan-revesz-antidiagonal-discrete-maximum.md) and [continuous Brownian positivity result](PROOF.md) are separate from this fixed-horizon theorem.

**Theorem.** Fix finitely many distinct positive \(t_1,\ldots,t_s\) and integer sequences \(n_j/N\to t_j\) each of fixed parity. Let \(W_N\) be the bilinear interpolation of \(S/N\) in coordinates divided by \(N\). Then jointly with \(W_N\) on compact rectangles,
\[
 (D_{n_j}^{\circ})_{j=1}^s\ \Longrightarrow\ (P_j)_{j=1}^s,
 \qquad
 \mathcal L((P_j)\mid W)=\bigotimes_{j=1}^s{\rm Poisson}\big(c_j D_{t_j}(W)\big),
 \tag{1}
\]
where \(W\) is a standard Brownian sheet, \(D_t(W)\) is its antidiagonal time-occupation density as in (4.4), and \(c_j=1\) for even \(n_j\) and \(c_j=2\) for odd \(n_j\). The convergence is uniform conditional on all signs in an old square \([1,H]^2\), for arbitrary \(H\) with \(H^2=o(N)\), over every realization there. At a single time \(D_t(W)\) is standard Rayleigh, with density \(x e^{-x^2/2}\) on \(x>0\). In particular \(\liminf D_n^\circ=0\) almost surely, even along each parity. For the literal convention including the deterministic axis zero, the corresponding liminf is 1.

## 1. Uniform bounds and separated configurations

All constants may depend on the fixed times and moment orders. Throughout, conditioning on the old square is allowed. Uniform exponential moments hold for each individual count. For its left half, revealing successive rows along \(i_1<\cdots<i_k\le n/2\), the \(\ell\)-th conditional point mass is at most \(C/\sqrt{n(i_\ell-i_{\ell-1})}\), \(i_0=0\): even if some rows intersect the old square, columns from \(H+1\) up to \(n-i_\ell\) supply at least \(c n(i_\ell-i_{\ell-1})\) fresh entries. The Dirichlet integral of the product of successive gap powers \(-1/2\), or integration over the boxes \(\prod[g_\ell-1,g_\ell]\) of the integer gaps, gives
\[
  \mathbb E\binom{D_{n,\rm left}^\circ}{k}
                \le C^k/\Gamma(1+k/2).
\]
Transpose for the right half and use Cauchy–Schwarz. This bounds \(\mathbb E e^{a\sum_j D_{n_j}^\circ}\) uniformly for every finite \(a>0\), by the binomial expansion and Hölder.

For moments with distinct selected points, first restrict all coordinates to be at least \(\varepsilon N\) and all pairs of first coordinates and all pairs of second coordinates to be separated by at least \(\delta N\). The discarded contribution is negligible as first \(\delta\downarrow0\), then \(\varepsilon\downarrow0\). Here are bounds that also apply uniformly conditional on old:
* The probability of any endpoint-strip zero among the finitely many lines is \(O(\sqrt\varepsilon)\), since the individual point probability is at most \(C/\sqrt{Ni}\) at left index \(i\le\varepsilon N\), then transpose. This many fresh entries remain even if \(i\le H\), by excluding only the first \(H\) columns.
* For two bulk sites on the same line at index distance \(d\), their common prefix part has \(\Theta_\varepsilon(N^2)\) entries and an exclusive part has \(\Omega_\varepsilon(Nd)\), unaffected by the old square (which is common). Conditioning on the remaining exclusive part, two binomial point bounds give \(C_\varepsilon/(N\sqrt{Nd})\). Thus the probability of any such close pair of zeros is \(O_\varepsilon(\sqrt\delta)\).
* For sites on distinct lines, at least one coordinate gap is \(\Omega(N)\), since their sums differ by \(\Omega(N)\). Thus at least one exclusive part has \(\Omega_\varepsilon(N^2)\) entries, as does the common part. The joint point bound is \(C_\varepsilon/N^2\), including if one coordinate is identical. The number of pairs where either coordinate is within \(\delta N\) is \(O(\delta N^2+N)\). 

Multiply any bad-event indicator by a fixed power of the total count and use Cauchy–Schwarz and the uniform exponential moments. This proves the discarded-moment assertion, also with a bounded characteristic-function factor.

## 2. Parity-correct local limits with sheet observations

At a good configuration \(z_r=(i_r,j_r)\), \(1\le r\le k\), write \(u_r=z_r/N\). Take any finite set of observation coordinates \(q_l\) of the interpolated field and real \(\lambda_l\). The following Fourier local limit holds uniformly over good configurations and the old realizations, when all selected rectangle sizes \(i_rj_r\) are even:
\[
 N^k\,\mathbb E\!\left[e^{i\sum_l\lambda_l W_N(q_l)}
        \prod_r {\bf1}_{\{S(z_r)=0\}}\mid{\rm old}\right]
 =
 2^k\,\varphi_{W(u_1),\ldots,W(u_k)}(0)\,
       \mathbb E[e^{i\sum_l\lambda_l W(q_l)}\mid W(u_r)=0\ \forall r]+o(1).
 \tag{2}
\]
If a selected rectangle size is odd the left side is zero. To justify (2), its Fourier inversion integrand for the target coordinates is \(\pi\)-periodic in each variable on the eligible configurations: shifting that coordinate by \(\pi\) multiplies the integrand by the deterministic sign \((-1)^{i_rj_r}\). Every selected site has a fresh small rectangle of side \(\lfloor \min(\delta,\varepsilon)N/3\rfloor\) just below and to its left. Within each rectangle every entry has the same vector \(v_r\) of target membership indicators. The rectangles are disjoint, and the membership matrix has diagonal ones and is lower triangular when targets are ordered by increasing first coordinate (earlier rectangles in that order of targets cannot contain the small rectangle at \(z_r\)). It is integral unimodular. Each such rectangle has \(\Omega_{\varepsilon,\delta}(N^2)\) entries. Their characteristic factors are \(\cos(v_r\cdot\theta+\gamma/N)\) with \(|\gamma|\le\sum_l|\lambda_l|\), even for bilinear observations. The elementary Gaussian bound for \(|\cos|\) away from \(\pi\mathbb Z\) and the unimodular change of torus coordinates therefore concentrate the integral near \(\theta=0\) modulo \(\pi\) on scale \(1/N\), with an integrable Gaussian bound after rescaling. More explicitly, each rectangle gives a bound \(C_\lambda\exp[-cN^2{\rm dist}(v_r\cdot\theta,\pi\mathbb Z)^2]\); the product localizes all coordinates by invertibility.

On \(\theta=w/N\), fixed bounded \(w\), the characteristic product converges to that of the joint Gaussian observations and targets, by the expansion of each independent centered sign's characteristic factor and the prefix covariance formula; all coefficients are \(O(1/N)\). The old square's deterministic phase is \(O((1+|w|)H^2/N)=o(1)\), and its removal changes the covariance by \(O(H^2/N^2)\). Dominated integration gives (2) by Gaussian Fourier inversion, with the factor \(2^k\) from the torus of periods \(\pi\) instead of \(2\pi\). The targets' covariance is nonsingular by the same membership rectangles. The Gaussian expression varies continuously on the good compact regions. If needed, uniformity follows by taking a convergent subsequence of any proposed contradicting sequence of good configurations; the foregoing bound and expansion apply to that subsequence.

On an even antidiagonal only even \(i\) are eligible. On an odd antidiagonal all \(i\) are eligible. Accordingly, the Riemann-sum contribution per selected target to the factor \(2^k\) in (2) is multiplied by \(1/2\) or \(1\), respectively. Summing over ordered distinct selections on each line gives the mixed factorial moments with sheet observations, with the factors \(c_j^{k_j}\) in (1). There is no \(k_j!\) divisor for an ordered falling factorial.

For clarity, the limiting integrals are exactly the Gaussian mixed local-time moments:
\[
 \mathbb E\!\left[e^{i\sum_l\lambda_l W(q_l)}
                   \prod_j D_{t_j}(W)^{k_j}\right].
 \tag{3}
\]
Use sharp bands of width \(2h\) divided by \(2h\); the simultaneous density construction in the antidiagonal continuity note gives the almost-sure limits. On good regions Gaussian densities and conditional characteristic functions converge as \(h\to0\) under bounded integration. To remove the regions discarded above, the Gaussian one- and two-point density upper bounds are the continuous analogues of §1, uniformly for the band averages: single endpoint bound \(C u^{-1/2}\); bulk same-line pair bound \(C_\varepsilon|u-u'|^{-1/2}\); bulk distinct-time pair bounded by \(C_\varepsilon\) when either coordinate gap is small, because the other gap is macroscopic. The common and exclusive sheet increments give these bounds directly. Thus the relevant one- or two-fold nonnegative band integrals over those regions have expectations tending to zero. They are bounded by the first or second powers of the sum of the entire band integrals; those sums have uniformly bounded moments of every order. Indeed at each fixed \(t\), substitute \(s=tv\) and rescale to a standard bridge as in the continuum note. Its ordered \(k\)-point density is bounded by its value at zero,
\[
 (2\pi)^{-k/2}\prod_{\ell=1}^{k+1}(v_\ell-v_{\ell-1})^{-1/2},
 \qquad 0=v_0<v_1<\cdots<v_k<v_{k+1}=1,
 \tag{4}
\]
whose integral is finite; this follows by conditioning Brownian motion on endpoint zero. Hölder across times bounds the sum's moments. Interpolating the vanishing \(L^1\) mass of any discarded band integral with its uniform higher moments and using Hölder for the remaining factors proves the removal and (3), including the observation factor. Variation of \(n_j/N\) to \(t_j\) changes only the Riemann-sum positions and good-region boundaries, which have zero Lebesgue measure.

## 3. Identification, fixed-time constants and the old liminf wording

By (4), the fixed-time limiting density has moments
\[
 \mathbb E D_t^k
 =k!(2\pi)^{-k/2}
     \frac{\Gamma(1/2)^{k+1}}{\Gamma((k+1)/2)}
 =2^{k/2}\Gamma(1+k/2).
\]
These are the Rayleigh moments, which determine its law (the Rayleigh exponential moments are finite at every real argument; the same bounds follow from the moment series). Therefore the joint Cox count vector in (1) also has exponential moments of all positive orders, by Hölder in the finitely many \(D_{t_j}\). The mixed factorial-moment convergence determines the joint characteristic functions with any finitely many sheet observations: expand \(\prod_j(1+z_j)^{D_{n_j}^\circ}\) in factorial powers, use the exponential moment bound from §1 with a larger choice of each coefficient modulus to bound the absolute series tail uniformly, and take \(z_j=e^{i\theta_j}-1\). On the limit this expansion is exactly the conditional Poisson generating function by (3). Finally the bilinear fields are tight on compact rectangles. Indeed bilinear weights in one coordinate are \(w_i(x)={\bf1}_{i\le\lfloor Nx\rfloor}+(Nx-\lfloor Nx\rfloor){\bf1}_{i=\lfloor Nx\rfloor+1}\); at fixed \(y\),
\(\sum_i(w_i(x)-w_i(x'))^2\le N|x-x'|\) and \(\sum_jw_j(y)^2=O(N)\). The sign moment inequality and the same bound in the other coordinate give \(L^p\) increments \(O_p(|q-q'|^{1/2})\) for arbitrarily large \(p\); Kolmogorov yields tightness. The old square contributes a deterministic uniformly \(o(1)\) field and deleting it only decreases these variance bounds for the random part. The observations determine the joint continuous-field law, proving (1) and the stated uniformity.

It follows that \(\mathbb E D_{2n}^\circ\to\sqrt{\pi/2}\) and \(\mathbb E D_{2n+1}^\circ\to\sqrt{2\pi}\). For the first limit, a direct check is that only \(i=2r\) contribute, with central binomial probability asymptotic to \(1/\sqrt{2\pi r(n-r)}\) away from the endpoints. The printed \(\sqrt{\pi/8}\) in the preceding argument is therefore not the interior mean; including an axis zero adds one, not a rescaling. Nevertheless (4.3) with the interior convention holds: on either parity the limiting mass at zero is \(\mathbb E e^{-cR}>0\) for standard Rayleigh \(R\) and \(c=1\) or \(2\). Choose deterministic \(n\)'s of that parity so rapidly increasing that the previously exposed entire box has side \(H\) with \(H^2=o(n)\). The uniform conditional version of (1) gives a fixed positive lower bound on the chance of no interior zeros at each stage, regardless of earlier stages. Iterating conditional failure probabilities proves infinitely many such stages almost surely, on each parity. If the empty row/column endpoint is counted, these stages have exactly one zero. 

**Priority scope.** The cited original supplies the old liminf claim and the even-time first moment as printed, not the parity-split fixed-horizon law, the joint Cox limit or a valid argument by that first moment for the intended liminf. Targeted searches for this problem's mixed-Poisson/parity law found related two-parameter level-crossing and Brownian sheet local-time papers but no prior matching limit. This finite set of distinct macroscopic time coordinates is not process-level convergence of the rapidly fluctuating discrete counts.
