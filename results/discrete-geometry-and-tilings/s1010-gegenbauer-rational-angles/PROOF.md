# Rational-angle roots of Gegenbauer polynomials, for every positive rational parameter

Fix \(\lambda>0\) rational. We give an exact finite determination of all pairs
\[
  0<a/b<1,\quad (a,b)=1,\quad n\ge1,\qquad
  C_n^\lambda(\cos(\pi a/b))=0,
\]
apart from the explicit infinite families described below. In particular:

* If the reduced denominator of \(\lambda\) is even, the full answer is \(a/b=1/2\) and \(n\) odd. The same conclusion holds for all nonintegral positive rational \(\lambda\) except possibly \(\lambda=A/3\), \(A\equiv2\pmod3\). In that subcase the only extra candidate angles are \(\pi/6,5\pi/6\), with an explicit finite cutoff in the degree.
* If \(\lambda=1\), the exact answer is \(b\mid n+1\).
* If \(\lambda=L\ge2\) is an integer, all non-equatorial exceptions satisfy the **uniform angle denominator bound**
\[
       b\le (L-1)\prod_{\substack{p\text{ prime}\\p\le 2L}}p .
       \tag{1}
\]
For each such denominator an explicit polynomial calculation over its cyclotomic field gives exactly the degrees \(n\). This is a finite determination of the entire rational-angle exceptional set for a fixed \(L\), not a cutoff that depends on a given angle without bounding the angles.

Consequently, for every positive rational \(\lambda\) the rational angles giving no zero in any degree can be determined. For the even-denominator parameters we also obtain a closed form for **all** the gegenbadly approximable numbers, and, for all rational parameters, the classification is exact apart from a finite computable lookup for the exceptional roots.

**Priority and scope.** [Rubin's Question 1 (2000)](https://www.math.bas.bg/~fcaa/volume3/n3/jruboppr.pdf) asks which degrees vanish at a fixed \((\lambda,\cos\theta)\), in connection with spherical-section injectivity. This solves its rational-\(\lambda\), rational-angle scope only. [Bilyk–Mastrianni–Steinerberger (2023 preprint, 2024 publication), after Corollary 4](https://arxiv.org/pdf/2308.00694#page=3) ask for rational angles avoiding all Gegenbauer roots for a fixed parameter. Their Theorem 2 gives the needed leading-phase criterion and a degree check for a *given* rational angle when that phase is nonzero. We use this and do not claim new Darboux estimates, or a full answer for arbitrary real \(\lambda\) at rational angles or for irrational angles. The special integer parameter \(L=2\) away from the equator is implicit in [Van Cyr's theorem on the Gutkin tangent equation](https://arxiv.org/abs/1103.5072), by differentiating \(C_{n+1}^1\). The arithmetic of large-degree Jacobi factors and Legendre derivatives in [Nguyen-Dang, arXiv:2611.35364](https://arxiv.org/abs/2611.35364) is distinct from the present all-degree angle obstruction and denominator bound.

## 1. Nonintegral rational parameters: a one-prime argument

Use the monic normalization in \(X=2x\). The coefficient formula from \((1-Xt+t^2)^{-\lambda}\) gives
\[
 H_n(X)=\frac{n!}{(\lambda)_n}C_n^\lambda(X/2)
  =X^n+\sum_{j=1}^{\lfloor n/2\rfloor}(-1)^j
      \frac{n^{\underline{2j}}}{j!(\lambda+n-j)_j}X^{n-2j}.
 \tag{2}
\]
Here the rising and falling factorials have their usual meanings. Take a prime \(p\) of the reduced denominator of \(\lambda\), and put \(u=-v_p(\lambda)\ge1\). The valuation of \((\lambda+n-j)_j\) is \(-uj\), since each integer shift of \(\lambda\) has valuation \(-u\). Also \(n^{\underline{2j}}/j!=\binom n{2j}(2j)!/j!\) is integral. Thus the \(j\)-th non-leading coefficient has valuation at least \(uj\), and for \(p=2\) at least \((u+1)j\) since \(v_2((2j)!/j!)=j\).

Let \(\zeta=e^{\pi i a/b}\), \(X=\zeta+\zeta^{-1}\), work in its cyclotomic field at a place above \(p\), and normalize \(v_p(p)=1\). If \(H_n(X)=0\), reduction of (2) forces \(\overline X=0\), hence \(\overline\zeta^2=-1\). The prime-to-\(p\) order of \(\zeta\) is the order of its reduction, because reduction is injective on roots of unity of order prime to \(p\).

For \(p=2\) the reduction has order one, so \(\zeta\) has \(2\)-power order. Orders one and two are outside \(0<\theta<\pi\), and order four gives \(X=0\). For primitive order \(2^e,\ e\ge3\), \(v_2(X)=2^{2-e}<1\): write \(X=\zeta^{-1}(1+\zeta^2)\), and \(-\zeta^2\) has order \(2^{e-1}\), so apply \(v_2(1-\xi)=1/\varphi(2^{e-1})\) for the corresponding primitive root. The leading term of (2) then has strictly smaller valuation than every other term, since \((u+1)j>2jv_2(X)\), a contradiction.

For odd \(p\) the reduction has order four. Write \(\zeta=\omega\xi\) with \(\omega\) of order four and \(\xi\) of \(p\)-power order \(p^e\). If \(e=0\) again \(X=0\). If \(e\ge1\) then \(X=\omega(\xi-\xi^{-1})\) and \(v_p(X)=1/\varphi(p^e)\) since \(\xi^2\) is primitive. (The valuation of \(1-\xi^2\) follows, for instance, from \(\Phi_{p^e}(1)=p\) and equality of the valuations of the conjugate factors.) The leading term is strictly lowest unless \(2/\varphi(p^e)\ge u\). This can only happen at \(p=3,e=1,u=1\). As one may choose any prime of the reduced denominator, the only nonzero-root case yet possible is denominator exactly three and \(\zeta\) primitive of order twelve, \(X=\pm\sqrt3\).

In that last case divide (2) by \(X^n\). All summands with \(j\ge2\) have positive \(3\)-adic valuation because \(v_3((2j)!/j!)\ge1\) for \(j\ge2\). The remaining expression modulo three is \(1-n(n-1)/(A+3n-3)\), where \(\lambda=A/3\). A zero therefore requires \(n\equiv2\pmod3\) and \(A\equiv2\pmod3\). At \(\theta=\pi/6\) the leading phase never vanishes: \((n+\lambda)/6-(\lambda+1)/2=(3n-2A-9)/18\) has distance at least \(1/18\) from the integers. Thus the explicit finite check of [Bilyk–Mastrianni–Steinerberger Theorem 2, (2)](https://arxiv.org/pdf/2308.00694#page=2) applies, with all possible zeros below \(160\lambda|1-\lambda|+1\) (using \(9\pi^2\sqrt3<160\)). See also the [tail exclusion in the proof of (8)](https://arxiv.org/pdf/2308.00694#page=9). The angle \(5\pi/6\) has the same zeros by Gegenbauer parity. All these finitely many checks are exact rational computations after taking out the parity factor in \(X\) and using \(X^2=3\). At \(X=0\) the generating function \((1+t^2)^{-\lambda}\) gives exactly the odd-degree zeros.

## 2. Positive integral parameters: a bounded conductor

For \(L=1\), \(C_n^1(\cos\theta)=\sin((n+1)\theta)/\sin\theta\), as claimed. Let \(L\ge2\), \(Z=\zeta^2\); the order of \(Z=e^{2\pi i a/b}\) is \(b\). For \(Z\ne1\), partial fractions of \((1-\zeta t)^{-L}(1-\zeta^{-1}t)^{-L}\) yield
\[
 C_n^L((\zeta+\zeta^{-1})/2)=0
 \quad\Longleftrightarrow\quad
 Z^{n+L}A_{n,L}(Z)-Z^{L-1}A_{n,L}(1/Z)=0,\qquad
 A_{n,L}(Z)=\sum_{j=0}^{L-1}(-1)^j
 \binom{L+j-1}{j}\binom{n+L-j-1}{L-j-1}(Z-1)^{L-1-j}.
 \tag{3}
\]
For verification, expand at \(u=1-\zeta t=0\); the coefficient of \((1-\zeta t)^{-(L-j)}\) is \((-1)^j\binom{L+j-1}{j}\zeta^{2L}/(Z-1)^{L+j}\). At the other pole it is \((-1)^L\binom{L+j-1}{j}\zeta^{2j}/(Z-1)^{L+j}\) on \((1-\zeta^{-1}t)^{-(L-j)}\). Extract \(t^n\), multiply by \(\zeta^n(Z-1)^{2L-1}\), and use the reciprocal identity in (3). Here \(A=A_{n,L}\) has degree \(L-1\); its leading coefficient is the positive \(j=0\) binomial, while \(|A(0)|\) is the sum of all the positive binomial products, strictly larger than its leading coefficient.

Write \(M=\prod_{p\le 2L}p\). There are at most \(2L\) terms in (3), with exponents in the low block \([0,L-1]\) and high block \([n+L,n+2L-1]\). Partition a vanishing sum of nonzero terms into minimal vanishing subsums. [Mann's theorem](https://doi.org/10.1112/S0025579300005210) says that in a minimal rational relation every root-of-unity ratio has order dividing the product of primes up to the number of terms. Therefore if one minimal subsum has two terms from the same block, their exponent difference \(h\) obeys \(1\le |h|\le L-1\) and \(b\mid M h\).

Otherwise every minimal subsum is a cross pair, with a term from each block. In a pair the ratio of the two powers of \(Z\) is rational, hence \(+1\) or \(-1\), so \(b\mid 2(n+L+i-j)\) for its high offset \(i\) and low offset \(j\) within their blocks. If \(b>4(L-1)\) this forces the same \(i-j\) in all pairs: subtract two such divisibility relations. The coefficients in the two blocks must then be proportional by one common sign after translating exponents by this common offset. Both block polynomials have nonzero constant and leading coefficients, forcing no offset, and the magnitudes of the constant and leading coefficients of \(A\) and its reciprocal are swapped and unequal. Thus this all-pair case is impossible for \(b>4(L-1)\). We have proved the stronger finite denominator filter
\[
 b\le4(L-1)\quad\text{or}\quad b\mid Mh\ \text{for some }1\le h\le L-1.
 \tag{4}
\]
Since \(M\ge6\), this implies (1).

## 3. Exact extraction of the degrees and the gegenbadly approximable set

For each \(b\ge3\) in (4), use \(Z\) a primitive \(b\)-th root; the answer is the same for every primitive choice by rational Galois conjugacy. Fix a residue \(s=n\bmod b\) and replace \(Z^{n+L}\) in (3) by \(Z^{s+L}\). The result is a polynomial in \(n\) with coefficients in \(\mathbb Q[Z]/(\Phi_b(Z))\). It is not identically zero. Indeed its \(j=0\) contribution in the partial-fraction expansion has the phase factor \(Z^{s+L}+(-1)^L\) and the top degree \(L-1\). If that factor is zero, the entire \(j=0\) contribution vanishes and the \(j=1\) phase factor is then \((-1)^L(1+Z)\ne0\), with degree \(L-2\). Here \(Z=\pm1\) was excluded. Thus take any nonzero rational coordinate polynomial in \(n\); its finitely many positive integer roots contain the candidates for that residue. Retain the roots congruent to \(s\) for which all rational coordinates vanish. This specifies a finite exact algorithm, by integer root bounds or the rational root theorem. For illustration, the lists of \((b,n)\) with \(b\ge3\) for \(L=2,3,4,5\) are respectively \(\varnothing,\varnothing,\{(3,3)\},\varnothing\); the exceptional cubic in the \(L=4\) case has roots at \(\pm1/2\). The theorem and the algorithm do not depend on these sample computations.

For \(\lambda=A/B\) reduced, the leading Darboux cosine at \(\theta=\pi a/b\) has a zero phase in some degree precisely when the linear Diophantine equation
\[
 2aB n-2Bb\ell=(A+B)b-2Aa
\]
is solvable. Since \((a,b)=1\), this is exactly \((A+B)b-2Aa\equiv0\pmod{2B}\); a solution may always be made positive by periodicity. The [Bilyk–Mastrianni–Steinerberger theorem](https://arxiv.org/pdf/2308.00694#page=2) says for \(\lambda\) not an odd integer that the rational-angle points that are gegenbadly approximable are precisely those avoiding both a zero leading phase and all exact zeros. Their work also excludes irrational angles and gives the nonexistence of gegenbadly approximable numbers for positive odd integral \(\lambda\). Combining with the algorithm gives a finite exact exclusion list apart from the explicit congruence. In the case \(B\) even, the congruence reduces to \(v_2(b)=1\) and \(a\equiv b/2\pmod B\); the equator is already on it and there are no other exact roots. In particular for positive nonintegral half-integer \(\lambda\), precisely the rational angles with \(b\not\equiv2\pmod4\) are gegenbadly approximable.

For geometric interpretation, the section-at-fixed-angle transform on the unit sphere in \(\mathbb R^D\) has nonzero-normalization multiplier \(C_n^{(D-2)/2}(\cos\theta)\), whereas the spherical cap transform in degree \(n\ge1\) has multiplier proportional to \(C_{n-1}^{D/2}(\cos\theta)\) with a nonzero factor. The latter follows by integrating the Gegenbauer differential equation from \(\cos\theta\) to \(1\). The constant mode is positive in both. Hence in every odd ambient dimension \(D\ge3\) these rational-angle transforms are injective **exactly** off the equator, and in even ambient dimensions the bad rational angles and exactly the missing degrees are computed by (3)–(4) or the \(L=1\) formula. Fixed-angle cone-volume data of a star body are the cap transform of \(\rho_K^D/D\), so have the identical injectivity condition; a missing degree yields nonuniqueness already by smooth small radial-power perturbations of a ball. No assertion about Rubin's separate irrational-angle inverse Sobolev question is made.
