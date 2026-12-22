# Leading Boyd–Lawton asymptotics for smooth real torus curves with simple slicing folds

This is a scoped extension of the companion *The degenerate Boyd–Lawton expansion for Deninger's polynomial*. Let \(P(x,y)\) be a nonzero Laurent polynomial, real-valued on the unit torus, and write \(p(s,\theta)=P(e^{is},e^{i\theta})\). Suppose:

1. \(p=0\) is a smooth real level set: the real gradient never vanishes there.
2. Every critical point of its projection onto \(\theta\) is a simple fold, meaning \(p_{ss}\ne0\) wherever \(p_s=0\) on the level set.
3. Away from these folds, write the real branches as \(s=s(\theta)\). Every point with \(s'(\theta)=0\) is isolated (equivalently there is no locally constant \(s\)-branch). At such a point \(j\) put
\[
 s(\theta_j+v)=s_j+b_j v^{r_j}+O(v^{r_j+1}),\qquad b_j\ne0,\quad r_j\ge2.
\]

Set \(R=\max_j r_j\) if there are such points. Then, for positive integers \(n\to\infty\),
\[
\begin{split}
 m(P(x,x^n))-m(P)={}&-\frac{n^{-1-1/R}}{2\pi}
       \sum_{j:r_j=R}
       \Re\!\left[C_j\operatorname{Li}_{1+1/R}
              (e^{i(ns_j-\theta_j)})\right]+o(n^{-1-1/R}),\\
 C_j={}&\frac{\Gamma(1/R)}{R|b_j|^{1/R}}
 \left(e^{\,i\,\operatorname{sgn}(b_j)\pi/(2R)}
       +e^{\,i(-1)^R\operatorname{sgn}(b_j)\pi/(2R)}\right).
\end{split}
 \tag{1}
\]
This is an expansion with possibly vanishing oscillatory leading coefficient at some \(n\), not a universal lower bound. If there are no stationary points, the error is \(O_J(n^{-J})\) for every \(J\). This rapid subcase is also consistent with Condon's regular reciprocal case. In particular the theorem applies to \(P=x+x^{-1}+Q(y)\) with \(Q\) a nonconstant real-valued Laurent polynomial and all level crossings \(Q=\pm2\) simple; on \(|Q|<2\) the finite phase orders are exactly the orders of its local critical points. The hypotheses exclude degenerate slicing folds or singular real torus curves.

If instead of allowing any finite \(r_j\) all stationary points are Morse (\(r_j=2\)) and every \(s_j/(2\pi)\) is rational, there is a full expansion in powers \(n^{-3/2-\ell}\) with periodic coefficients. We do not assert all higher orders for arbitrary degenerate stationary points.

## 1. Exact inverse slicing and reduction to torus roots

For fixed real \(\theta\), view \(P(x,e^{i\theta})\) after monomial multiplication in \(x\) as a polynomial in \(x\). Its leading Laurent coefficient is nonzero except at finitely many \(\theta\), unless \(P\) has no genuine \(x\) dependence, in which case the assertion is immediate. Denote its nonzero roots by \(\rho\), counted with multiplicity for such generic \(\theta\). The real-torus symmetry gives the reciprocal conjugation \(x\mapsto1/\bar x\) on roots for fixed real \(\theta\). The factorization and the identity
\[
 \prod_{x^n=e^{i\theta}}|x-\rho|=|e^{i\theta}-\rho^n|
\]
show that the leading coefficient cancels from the difference of the inverse-fiber log mean and the horizontal Jensen mean. For a unit or inside root the resulting integral term is \((2\pi n)^{-1}\int\log|1-\rho^n e^{-i\theta}|\,d\theta\); for an outside root it is \((2\pi n)^{-1}\int\log|1-\rho^{-n}e^{i\theta}|\,d\theta\). In particular each reciprocal conjugate inside/outside pair contributes twice the inside-root expression. These statements are pointwise off the finite exceptional fibers and extend in the integrated sense.

Insert an Abel factor in every logarithm and use the log power series. The limit of the integrated expressions as the factor increases to one is justified as in the Deninger companion: \(|1-\rho_0 z|\ge\rho_0|1-z|\) for \(|z|\le1\), \(1/2\le\rho_0<1\). The logarithms near torus roots have integrable finite-order singularities in the local analytic or square-root slicing coordinate. No entire local root arc can be an exceptional constant-phase zero \(e^{i(ns(\theta)-\theta)}=1\) for all sufficiently large \(n\), since then \(P(x,x^n)\) would be identically zero; for large \(n\) all distinct exponent pairs in \(P\) produce distinct exponents of \(x\). Roots uniformly separated from the unit circle have normalized moduli uniformly \(<1\), hence exponentially small terms.

This local separation can be chosen in a finite cover of the \(\theta\)-circle. At any fixed \(\theta\), isolate its finitely many unit roots in disjoint complex neighborhoods meeting the annulus, and use Rouché in those neighborhoods for nearby parameters. The rest of the roots stay uniformly off a smaller closed annulus by compactness and continuity of the polynomial there (even if a root goes to zero or infinity). On each of these neighborhoods, regular roots are single analytic branches, and fold roots are the pairs treated below. The finitely many fold values may be given disjoint neighborhoods of their parameter values and smooth cutoffs equal to one near each value; several distinct fold roots at the same value use disjoint root neighborhoods. Other contributions can be covered using ordinary smooth partitions on compact arcs away from the folds. The assumption of isolated stationary points makes their set finite: a regular zero level set on the compact torus has finitely many analytic components, the stationary points cannot accumulate away from a fold by analyticity, and they cannot accumulate at a simple fold since the local inverse slope there has magnitude comparable to \(|\theta-\theta_0|^{-1/2}\).

## 2. Every simple slicing fold has no slow term

At such a fold one can solve for \(\theta\) as a real analytic function of \(s\) since \(p_\theta\ne0\). Its first derivative is zero and second nonzero by assumption. The analytic one-dimensional Morse coordinate gives
\(\theta=\beta(u)=\theta_0+\epsilon u^2,\ s=S(u)\), where \(\epsilon=\pm1\), \(S\) is real analytic and \(S'(0)>0\) after choosing the sign of \(u\). Complexify this coordinate near zero. The two unit roots on the circle-pair side have angles \(S(u)\) and \(S(-u)\), \(u>0\); on the opposite side the two angles are \(S(iv)\) and \(S(-iv)=\overline{S(iv)}\), \(v>0\), so their \(x\)-roots are reciprocal conjugates and \(e^{iS(iv)}\) is inside the circle. There are exactly these two \(x\)-roots near the fold: \(p_{ss}\ne0\) makes the local \(x\)-root double, and the analytic parametrization gives both branches.

For the \(k\)-th Abel-series coefficient put \(m=kn\) and \(\delta=1/n\). Near the junction multiply by a cutoff equal to one near zero. After expanding the log, the two unit-root phases on the positive real parameter ray use \(S(\pm u)-\delta\beta(u)\) and differential amplitude \(\epsilon\,d\beta(u)\), since this is \(|d\theta|\) for \(u\ge0\). The evanescent pair contributes twice the phase \(S(iv)-\delta\beta(iv)\) with amplitude \(-\epsilon\,d\beta(iv)\). Indeed this is now \(|d\theta|\), and the normalized two reciprocal-conjugate terms have identical real parts, as §1 showed.

Pair each of the two real integrals with one outside contribution, using \(u=iv\) for the phase with \(S(u)\) and \(u=-iv\) for the phase with \(S(-u)\). The outside contribution is thus the oppositely oriented analytic differential amplitude for the very same phase along the matching ray. Ordinary nonstationary integration by parts on the two rays gives equal endpoint jets at zero and cancels them, exactly as in the Deninger companion. Concretely the coefficients are obtained by iterating \(g\mapsto (g/\Phi')'\) with \(\Phi\) the analytic phase; these jets are independent of the ray parametrization, and the cutoff is constant near zero. The remaining integrals after \(q\) integrations are uniformly \(O_q((kn)^{-q})\): on the real rays the phase derivatives stay away from zero, on the imaginary rays they do also, with \(\Im S(iv)>0\) ensuring a bounded decaying exponential; all amplitude and phase derivatives on fixed supports are uniformly controlled. This proves the no-slow-term assertion even when other roots are regular at that same parameter value. Individual uncombined root contributions were not assumed smooth at the fold.

## 3. The stationary coefficient and the sum over modes

A regular unit root contributes \(e^{ik(ns(\theta)-\theta)}\) in the Fourier expansion, with outside factor \(-1/(2\pi nk)\) and a real part. Away from stationary neighborhoods the same integration by parts gives arbitrary inverse powers of \(kn\). Near a stationary point of order \(r\), the \(r\)-th phase derivative of \(s(\theta)-\theta/n\) is bounded away from zero independently of \(n\), so the order-\(r\) van der Corput estimate with a fixed smooth cutoff is \(O((kn)^{-1/r})\), uniformly in \(n,k\). For each fixed \(k\), one-dimensional finite-type stationary phase gives the first term
\[
 (kn)^{-1/r} C_{r,b}\, e^{ik(ns_j-\theta_j)}
     +o_k(n^{-1/r}).
\]
For instance use a signed analytic local coordinate taking \(s-s_j\) exactly to \(b t^r\) with derivative one at zero. The positive and negative rays give respectively \(\Gamma(1/r)e^{i\,\operatorname{sgn}(b)\pi/(2r)}/(r|b|^{1/r})\) and its counterpart with \((-1)^r b\), by the one-sided oscillatory Gamma integral; the fixed multiplier \(e^{-ik\theta}\) is evaluated at \(\theta_j\). The smooth amplitude error is lower order by this same local change and nonstationary integration on the complementary part. Use the uniform van der Corput bound with \(\sum_k k^{-1-1/R}<\infty\) to remove the Abel parameter and pass from fixed-\(k\) asymptotics to the whole sum. Lower orders \(r<R\) have negligible contributions on this scale. Summing the main terms gives (1), without approximating potentially resonant phases by a Taylor expansion.

For the stated periodic all-orders Morse case, use parametrized ordinary stationary phase at the unique nearby critical point of \(s(\theta)-\theta/n\). For each stationary point, write \(a=s''(\theta_j)\ne0\) and \(\sigma=\operatorname{sgn}(a)\). The shifted phase on multiplication by \(n\) is \(ns_j-\theta_j+\gamma_n\), where \(\gamma_n=-1/(2an)+O(n^{-2})\). Stationary phase produces a series with real analytic coefficients in \(1/n\), factors \(e^{i\sigma\pi/4}i^\ell\), and polylogarithms \(\operatorname{Li}_{3/2+\ell}(e^{i(ns_j-\theta_j+\gamma_n)})\). For rational \(s_j/(2\pi)\), the unshifted phase is periodic, so away from unity the expansions are ordinary Taylor expansions. At unity apply Jonquière's formula as in the Deninger proof: \(\gamma_n\) has sign \(-\sigma\), and the singular term times \(e^{i\sigma\pi/4}i^\ell\) is purely imaginary, since its phase is \(e^{i\sigma\pi/4}i^\ell e^{i\sigma\pi(\ell+1/2)/2}\). The real part sees only the analytic series. Uniform mode summation follows exactly as above, now with each subsequent stationary term decaying in \(k\) one power faster. This proves the periodic expansion in that subcase.

[Condon's 2012 paper](https://arxiv.org/abs/1111.0241) has a general power expansion under nonvanishing of \(P_y\) on the torus zero set and identifies the degenerate issue where it vanishes. The stationary points in (1) are precisely such omitted points in this smooth real regime. The general estimates and special regular-family expansions of [Brunault–Guilloux–Mehrabdollahei–Pengo (2024)](https://doi.org/10.5802/aif.3611) are distinct; targeted searches did not locate this real fold cancellation plus finite-type critical-point formula.
## Reviewed companion from the December campaign

# Editorial proof and literature audit: K0709  PASS. Complete lead and Deninger companion read. Inverse-fiber product and Jensen exact, Abel limit locally integrable, simple folds match holomorphic endpoint jets along real and imaginary rays with correct signs and uniformly bounded nonstationary remainder. Finite-type stationary phase constants and uniform k-summable estimates valid; Morse polylog resonance singular terms purely imaginary and cancel, yielding periodic all-orders series. Deninger curvature Taylor and explicit coefficient c1(3)>0 checked. Condon theorem excludes P_y zero and predicts Deninger leading numerically; Brunault et al general rate distinct. Fresh Luca Blanchi Dec20 https://hexagonmath.org/pdf/2612.04806v1 proves Deninger leading and next term along multiples of six, credit as later independent overlapping result, not claim first disclosure. Broader simple-fold finite-type theorem and all-order rational Morse periodic expansion remain distinct. Own exact lead and companion commits both Dec17 UTC. No same general theorem in current AI catalogue or solved-conjectures paths. See [condon-deninger-mahler-degenerate-asymptotics](condon-deninger-mahler-degenerate-asymptotics.md).

## Related independent work

Luca Blanchi, [Hexagon 2612.04806v1](https://hexagonmath.org/2612.04806v1), December 20, independently obtains Deninger leading asymptotics and the nonzero n^{-5/2} term along multiples of six. The dated exact lead commit 91074663d7c24025fa5046231ca27c0978993c80 (December 17) and companion commit 9fa50d4e035dfd2d329b91deb6358899eed70800 (December 17) precede that posting; these dates alone do not establish first public accessibility. The generic simple-fold finite-type oscillatory and rational Morse all-orders periodic analysis are distinct broader scope.
