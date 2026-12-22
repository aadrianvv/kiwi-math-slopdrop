# Exponential-square means of Dirichlet block-reflection symbols grow as a power

17 December 2026. Research draft, independently proof-checked. We compute the exact power exponent, as a finite-computable variational limit, for a natural family of contractive permutation-diagonal Dirichlet symbols. For every even base at least six the family has an exact threshold: finite limit \(1/(1-B)\) below \(B=1\), asymptotic \(\sqrt{\pi\log(1/(1-r^2))/\log b}\) at it, and strictly positive power exponent above it, where \(B=(\rho A_b)^2/\log b\) is the normalized variance. In particular an explicit symbol \(F\) of norm at most \(0.99\) has exponential-square mean at least a positive power of \(1/(1-r^2)\) as \(r\uparrow1\), with proven logarithmic exponent greater than \(1/100\). This gives a quantitative lower answer to [Hedenmalm's 2010 Oberwolfach Problem 4, printed p. 2871](https://publications.mfo.de/bitstream/handle/mfo/3207/OWR_2010_49.pdf?isAllowed=y&sequence=1#page=59), not the optimal growth over all symbols.

The problem defines \(\mathcal D_0^{\odot2}\) by representations \(F(z)=\sum_j t_j f_j(z)g_j(z)\), where each of \((f_j),(g_j)\) is an orthonormal basis of the Dirichlet space with basis \(z^j/\sqrt j\), \(j\ge1\), \(t_j\ge0\) are bounded, and the norm is the infimum of \(\sup t_j\). For \(\|F\|<1\) it asks the growth of the radial integral of \(\exp(|F|^2/\log(1/(1-r^2)))\). Normalized circle probability versus arc length does not change the power exponent. We write \(J_F(r)\) for the normalized mean.

**Prior.** The block reflection idea is Zachary Chase's, in [Hedenmalm–Shimorin (2020), Theorem 1.7.3 and §8](https://arxiv.org/pdf/1903.12223#page=21), where it gives a second-moment asymptotic variance about \(1.7208\). We use slightly simpler contiguous blocks and the same mechanism; our conclusion is about exponential means, not a new asymptotic-variance estimate. [Aistleitner–Gantert–Kabluchko–Prochno–Ramanan (2022)](https://arxiv.org/abs/2012.05281) and [Frühwirth–Juhos–Prochno (2022)](https://arxiv.org/abs/2107.12860) study large deviations of geometric lacunary sums and the relevant real-observable pressure. Below is a self-contained pressure transfer that keeps the two-dimensional modulus and computes the radial growth for these Dirichlet symbols. Targeted searches including [Hedenmalm's 2026 Dirichlet symbols preprint](https://arxiv.org/abs/2608.04666) located no matching mean-growth statement.

## 1. The canonical family and uniform radial cutoff

Fix an integer \(b\ge2\) and \(0<\rho<1\). For \(j\ge0\) set \(I_j=\{b^j,\ldots,b^{j+1}-1\}\). Reverse each interval by \(\pi(k)=(b+1)b^j-1-k\) on \(I_j\). Then
\[
 F_{b,\rho}(z)=\rho\sum_{k\ge1}\frac{z^{k+\pi(k)}}{\sqrt{k\,\pi(k)}}
   =\rho\sum_{j\ge0}c_j z^{(b+1)b^j-1},\qquad
 c_j=\sum_{k\in I_j}(k\pi(k))^{-1/2}.
\]
This is a representation by two permuted orthonormal bases, with \(t_k=\rho\); hence the literal \(\mathcal D_0^{\odot2}\) norm is at most \(\rho\). The sums converge locally absolutely. A Riemann sum on \([1,b]\), with uniformly bounded derivatives after scaling, gives
\[
 c_j=A_b+O_b(b^{-j}),\qquad
 A_b=\int_1^b\frac{dt}{\sqrt{t(b+1-t)}}=2\arcsin\frac{b-1}{b+1}.
\]
In fact the second denominator uses \(b+1-t-b^{-j}\) instead of \(b+1-t\); both factors stay bounded away from zero on the summation grid and this changes the Riemann sum by \(O_b(b^{-j})\) as well.

Set \(n=\lfloor\log_b(1/(1-r))\rfloor\), \(L=\log(1/(1-r^2))\), and \(e(x)=e^{2\pi i x}\). For \(S_n(x)=\sum_{j=0}^{n-1} e(b^j x)\), uniformly in \(x\),
\[
 F_{b,\rho}(r e(x))=\rho A_b\,e(-x) S_n((b+1)x)+O_b(1).
\]
To see this, sum the absolute coefficient errors, replace \(r^{(b+1)b^j-1}\) by \(1\) for \(j<n\) with total error at most \(C_b(1-r)\sum_{j<n}b^j=O_b(1)\), and discard \(j\ge n\) using \(\sum_{k\ge0}\exp(-c_b b^k)<\infty\). The estimate uses \(b^{-1}<(1-r)b^n\le1\). Also \(L=n\log b+O_b(1)\). Since \(|S_n|\le n\) and multiplication by \(b+1\) preserves circle probability, with \(B=(\rho A_b)^2/\log b\) we obtain
\[
 \log J_{F_{b,\rho}}(r)=\log\int_0^1 \exp(B|S_n(x)|^2/n)\,dx+O_b(1).       \tag{1}
\]
Indeed the exponents themselves differ by \(O_b(1)\) before integrating.

## 2. Exact exponent from bounded cylinder distortion

Identify complex numbers with vectors in \(\mathbb R^2\), and for \(t\in\mathbb R^2\) put
\[
 P_b(t)=\lim_{N\to\infty}N^{-1}\log\int_0^1 e^{\,t\cdot S_N(x)}dx.
\]
Here and below the exponential with real exponent is written \(\exp\) when confusion with \(e(x)\) might be possible. Existence of this pressure and a useful quantitative error can be proved using base-\(b\) cylinders. Define
\[
 Z_N(t)=b^{-N}\sum_{a=0}^{b^N-1}\exp\big(t\cdot S_N(a/b^N)\big),\qquad
 C_b=2\pi/(b-1).
\]
On any \(N\)-cylinder \([a/b^N,(a+1)/b^N)\), the variation of \(t\cdot S_N\) is at most \(C_b|t|\), by summing the derivative bounds \(2\pi |t| b^j\). Concatenation of an \(N\)-digit left endpoint and an \(M\)-digit suffix gives
\[
 |\log Z_{N+M}(t)-\log Z_N(t)-\log Z_M(t)|\le C_b|t|,
\]
because the prefix cross-error is the same cylinder variation and the suffix sum is exactly the \(M\)-digit sum after multiplying by \(b^N\) modulo one. The upper and lower Fekete lemmas after adding or subtracting \(C_b|t|\) give the common limit, and applying the inequality to arbitrarily many copies of a fixed \(N\) gives
\[
 |\log Z_N(t)-N P_b(t)|\le C_b|t| .
\]
The actual integral has log within \(C_b|t|\) of \(\log Z_N(t)\). Thus this convergence is locally uniform, \(P_b\) is continuous (also directly 1-Lipschitz from \(|S_N|\le N\)), and \(P_b(t)\le|t|\) and \(P_b(0)=0\).

The two-dimensional Gaussian identity gives exactly
\[
 \int_0^1 \exp(B|S_n|^2/n)\,dx
  =\frac{n}{4\pi B}\int_{\mathbb R^2}\exp\!\left(-\frac{n|t|^2}{4B}\right)
       \left(\int_0^1\exp(t\cdot S_n(x))\,dx\right)dt .
\]
Complete the square in the right integral for each \(x\), and use Tonelli. On compact \(t\)-sets the exponent divided by \(n\) converges uniformly to \(P_b(t)-|t|^2/(4B)\). Away from \(|t|\le\max(1,8B)\) it is bounded by \(-|t|^2/(8B)\). The elementary Laplace principle follows: lower-bound on an arbitrarily small fixed ball touching a maximizer, upper-bound by the compact supremum and the Gaussian tail. Therefore (1) yields
\[
 \boxed{\quad\lim_{r\uparrow1}\frac{\log J_{F_{b,\rho}}(r)}{\log(1/(1-r^2))}
 =\kappa_{b,\rho}:=\frac1{\log b}\max_{t\in\mathbb R^2}
       \left(P_b(t)-\frac{|t|^2}{4B}\right).\quad}                            \tag{2}
\]
The maximum lies in \(|t|\le4B\), since outside that ball the objective is negative, and it is nonnegative at \(0\). Thus \(\log Z_N/N\) approximates its integrand uniformly there with a known \(O_b(B/N)\) error, and any finite mesh on the ball with its Lipschitz error gives a certificate for the exponent. This is an exact statement for the displayed family, not a claimed universal extremum.

## 3. Explicit power lower bound without pressure numerics

Take \(b=16,\rho=99/100\), and a base-\(b\) digit law
\[
 \nu_i=b^{-1}(1+a\cos(2\pi(i+1/2)/b)),\quad a=4/5,\quad i=0,\ldots,b-1.
\]
Let \(\mu\) be the law of \(X=\sum_{j\ge1}D_j b^{-j}\) for iid digits with distribution \(\nu\), and \(m_\nu=\mathbb E_\mu e(X)\). Then the exponent before division by \(\log b\) in (2) is at least
\[
 B|m_\nu|^2-\mathcal E(\nu),\qquad
 \mathcal E(\nu)=\sum_i\nu_i\log(b\nu_i).                                     \tag{3}
\]
For clarity, \(S_n/n\to m_\nu\) under \(\mu\) by the Bernoulli shift ergodic theorem (or approximate \(e\) by functions of a fixed number of digits and use the law of large numbers on disjoint blocks). For any fixed desired tolerance choose a fixed \(K\) so \(S_n/n\) changes by at most that tolerance inside each \((n+K)\)-digit cylinder, by summing the derivatives or truncating the digits. The empirical log-likelihood per digit converges to \(\mathcal E\) by the iid law of large numbers. Select the union of \((n+K)\)-cylinders on which the likelihood is at most \(\exp((n+K)(\mathcal E+\epsilon))\) and all \(S_n/n\) lie within \(2\epsilon\) of \(m_\nu\). It has \(\mu\)-probability tending to one. Each cylinder's likelihood is its \(\mu\)-measure divided by its Lebesgue measure, so this union has Lebesgue measure at least \((1-o(1))\exp(-(n+K)(\mathcal E+\epsilon))\). Bound the integral on it and then let \(\epsilon\downarrow0\) to obtain (3).

All constants can be bounded by elementary rational inequalities. Symmetry of the digit law about \((b-1)/2\) gives \(m_\nu=-\prod_{j\ge1}w_j\), where \(w_j=\mathbb E_\nu\cos(2\pi(D-(b-1)/2)b^{-j})\). The first factor is \(-a/2\) by the uniform cosine square mean \(1/2\). The remaining factors satisfy
\[
 w_j\ge 1-\tfrac12\pi^2(b-1)^2 b^{-2j},\qquad j\ge2.
\]
Their product is at least \(1-\pi^2(b-1)^2/(2b^2(b^2-1))>0.98\) at \(b=16\), using \(\pi^2<10\). Hence \(|m_\nu|\ge0.392\). If \(c_i=\cos(2\pi(i+1/2)/b)\), the uniform mean of every odd power of \(c_i\) is zero (shift \(i\) by \(b/2\)), and all even-power means of positive degree are at most \(1/2\). The absolutely convergent expansion of \((1+a c_i)\log(1+a c_i)\) then gives
\[
 \mathcal E(\nu)\le a^2/4+a^4/(24(1-a^2))=28/135 .
\]
Finally \(A_{16}=2\arcsin(15/17)>2.14\), for example by the sine Taylor upper bound at \(1.07\), and \(\log16<2.78\). Thus \(B>1.6\), and
\[
 \kappa_{16,\,0.99}\ge
      \frac{1.6(0.392)^2-28/135}{2.78}>0.01 .
\]
The explicit norm-strict symbol therefore has \(J_F(r)=(1/(1-r^2))^{\kappa_{16,\,0.99}+o(1)}\) with a positive power, answering the requested growth qualitatively for the class and exactly for this canonical symbol. The elementary pointwise bound \(|F|\le\|F\|L\) only gives the universal upper exponent \(\|F\|^2\); the optimal universal exponent is not determined here.


## 4. Exact phase threshold for even \(b\ge6\), including the critical constant

Use these same symbols and assume \(b\) is even and \(b\ge6\). With \(L=\log(1/(1-r^2))\) and \(B=(\rho A_b)^2/\log b\),
\[
 J_{F_{b,\rho}}(r)\ \longrightarrow\ \frac{1}{1-B}\quad(B<1),\qquad
 J_{F_{b,\rho}}(r)\sim \sqrt{\frac{\pi L}{\log b}}\quad(B=1),
\]
and the power exponent in (2) is strictly positive for every \(B>1\).

**Future conditioning.** Under Lebesgue measure the digits of \(x\) are iid uniform. Write \(V_j=e(b^j x)\), and condition on all digits strictly after the digit in position \(j+1\). Then \(V_j\) is uniform on a rotated regular \(b\)-gon and every \(V_k\) for \(k>j\) is already measurable. For a projected unit-direction variable \(Y\) on such a polygon, the odd moments vanish by central symmetry, and
\[
 \mathbb E Y^2=1/2,\qquad \mathbb E Y^4=3/8 .
\]
These follow by expanding the relevant powers of cosine and canceling Fourier harmonics of degrees \(2,4\), not divisible by \(b\). The estimates are independent of the polygon's rotation. The conditional scalar log moment generating function is therefore
\[
 \log\mathbb E e^{sY}=s^2/4-s^4/64+O_b(s^6) \quad(s\to0)                 \tag{4}
\]
uniformly in the rotation. At every real \(s\) it is at most \(s^2/4\), strictly smaller for \(s\ne0\), uniformly on any compact interval avoiding zero. Indeed for \(k\ge2\), \(\mathbb E Y^{2k}\le1/2\) since \(|Y|\le1\), whereas the corresponding variance-\(1/2\) Gaussian moments are at least \(3/4\), and the second moments agree. Termwise comparison gives
\(\mathbb E e^{sY}\le e^{s^2/4}-s^4/96\).
Conditioning successively on the future in \(\sum_{j<n} t\cdot V_j\) gives
\[
 \log\mathbb E e^{t\cdot S_n}\le n|t|^2/4,
 \qquad n^{-1}\log\mathbb E e^{t\cdot S_n}
       =|t|^2/4-|t|^4/64+O_b(|t|^6)\quad(t\to0),                       \tag{5}
\]
and the uniform strict gap below \(|t|^2/4\) on each compact annulus also holds after the iteration. In the two-sided estimate we use that the conditional real moment generating function lies between the same two exponential factors, uniformly in the future, and the future factors are positive. In particular (5) passes to \(P_b\). For \(B>1\), the objective of (2) is positive for sufficiently small nonzero \(t\) by its positive quadratic term, proving the supercritical assertion.

**Subcritical.** The same conditioning with purely imaginary parameter \(t/\sqrt n\) gives the conditional characteristic factor \(1-|t|^2/(4n)+O_t(n^{-3/2})\), uniformly. Iterating with an additive error at most \(n\,O_t(n^{-3/2})\) proves \(S_n/\sqrt n\) converges in law to a centered two-dimensional normal \(Z\) of covariance \(I_2/2\). By the real bound in (5) and the Gaussian integral in §2, for each \(0<B'<1\),
\[
 \sup_n\mathbb E\exp(B'|S_n|^2/n)\le (1-B')^{-1}.
\]
For \(B<1\) choose \(B'\) strictly between \(B\) and \(1\) for uniform integrability. The cutoff estimate gives \(F_{b,\rho}/\sqrt L\) in modulus the same limiting distribution as \(\sqrt B\,|Z|\), and its exponential-square mean is uniformly integrable too: raise the exponential to the power \(B'/B\) in the cutoff exponent comparison (the error is uniformly bounded). As \(|Z|^2\) has the rate-one exponential distribution, this proves the stated finite limit.

**Critical.** Put \(I_n=\mathbb E\exp(|S_n|^2/n)\). In the Gaussian integral for \(I_n\), the exponent \(-n|t|^2/4+\log\mathbb E e^{t\cdot S_n}\) near zero is \(-n|t|^4/64+O_b(n|t|^6)\). Choose a small fixed ball on which it is at most \(-n|t|^4/128\); outside that ball use the strict compact-annulus gap in (5) and the same quadratic far-tail bound as in §2. On rescaling \(t=n^{-1/4}u\), dominated convergence gives
\[
 I_n\sim\frac{\sqrt n}{4\pi}\int_{\mathbb R^2}\exp(-|u|^4/64)\,du
       =\sqrt{\pi n}.                                                    \tag{6}
\]
It remains to compare the original radial mean with \(I_n\) to a factor \(1+o(1)\), rather than just a constant factor. Under the probability measure with density \(I_n^{-1}\exp(|S_n|^2/n)\) on the circle, \(|S_n|/n\to0\) in probability. In fact, for each \(\eta>0\), the linear sub-Gaussian bound in (5) and Chernoff on the two coordinates give
\(\mathbb P\{|S_n|\ge\eta n\}\le4e^{-n\eta^2/2}\).
Apply the Gaussian identity with an indicator of that event. For \(|t|\le\eta^2/4\), bound the restricted moment by \(e^{n|t|}\) times this probability, since \(|S_n|\le n\), making this region exponentially negligible. Outside it the unrestricted weighted moment is exponentially negligible by the same strict annulus and far-tail bounds. Division by (6) proves the tilted claim.

The actual difference of radial and cutoff exponents is, uniformly in \(x\), at most a constant times
\[
 \frac{|S_n((b+1)x)|+1}{n}+\frac{|S_n((b+1)x)|^2}{n^2}.
\]
This is the uniform additive symbol estimate of §1 before using \(|S_n|\le n\), and follows by expanding the square and \(L=n\log b+O_b(1)\). It is uniformly bounded and tends to zero in tilted probability, since \((b+1)x\) preserves the reference measure. Its exponential thus tends to one in the tilted expectation, showing that \(J_{F_{b,\rho}}(r)/I_n\to1\). Insert \(n=L/\log b+O_b(1)\) into (6) to get the exact critical asymptotic.
