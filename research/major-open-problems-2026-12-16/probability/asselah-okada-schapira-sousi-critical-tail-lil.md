# Exact moderate tails and the critical additive-walk law of the iterated logarithm

Companion to the [critical Gamma theorem](asselah-okada-schapira-sousi-critical-gamma-local-time.md). Proof checked independently internally; not externally refereed. Let \(r\) independent symmetric finite-range walks on \(\mathbf Z^{2r}\) start at zero, each with generating increment support and covariance \(\Sigma_i\). Write \(L_n(A)\) for the number of time tuples in \(\{0,\dots,n\}^r\) whose sum lies in \(A\). As in the critical Gamma theorem, put
\[
 \theta=2^{1-r},\qquad C=\frac{1}{2(2\pi)^{2r}}
      \int_{S^{2r-1}}\prod_i(\tfrac12\omega^\top\Sigma_i\omega)^{-1}\,d\sigma(\omega).
\]
For simple symmetric walks \(C=(r/\pi)^r/\Gamma(r)\).

**Theorem.** Fix a nonempty finite target \(A\). Let \(A_n=A+z_n\), with \(z_n\in\mathbf Z^{2r}\), and put
\[
 \eta_n=\frac{\sqrt{\log n}+\log(2+\max_{a\in A_n}|a|)}{\log n}.
\]
If \(\eta_n\to0\), \(b_n\to\infty\), and \(b_n\log(2+b_n)=o(\log(1/\eta_n))\), then
\[
 \log\Pr\{L_n(A_n)\ge |A|C(\log n)b_n\}\ \sim\ -\theta b_n .
 \tag{1}
\]
The equivalent is uniform for targets \(A+z\) in any deterministic envelope \(\max_{a\in A+z}|a|\le M_n\) satisfying the same condition with \(M_n\) in \(\eta_n\). In particular, for a fixed target any \(1\ll b_n=o(\log\log n/\log\log\log n)\) is allowed. Also, almost surely,
\[
 \limsup_{n\to\infty}\frac{L_n(A)}{C|A|\,\log n\,\log\log\log n}=2^{r-1}.
 \tag{2}
\]
The event can be taken simultaneously for all nonempty finite \(A\).

[Asselah–Okada–Schapira–Sousi, §7(ii)](https://math.univ-lyon1.fr/~schapira/articlespdf/Spitzer.PTRF.pdf#page=32) ask for critical tails. Formula (1) gives a specified moving-threshold regime, with an exponential rate on the normalized scale. It does not assert a rate at larger, localization-scale deviations. The result (2) is classical for \(r=1\) (Erdős–Taylor; see [Marcus–Rosen, 1994, Theorem 1.1](https://www.numdam.org/article/AIHPB_1994__30_3_467_0.pdf#page=4)) and for \(r=2\) identical walks at zero ([Marcus–Rosen, 1997, Theorem 1](https://www.numdam.org/item/AIHPB_1997__33_1_37_0.pdf#page=3)). Marcus–Rosen use dominant-term diagrams and high moments in the two-walk critical model; those are antecedents of our estimate. [Rosen's 1997 three-mutual-intersection theorem](https://doi.org/10.1214/EJP.v2-16) is about three walks equal to one another in dimension three, not their sum in dimension six. [Chen's additive walk LIL, Theorem 1.3 and condition (1.5)](https://web.math.utk.edu/~xchen3/AOP0171.pdf#page=5) requires strict subcriticality. No higher-\(r\) critical additive counterpart was located in these literature checks.

## 1. Quantifying the logarithmic-sector moment estimate

We use the ordered integral and exact compatible-order count from §§2–3 of the critical Gamma theorem and quantify all discarded pieces. For integer geometric horizons, set \(\Pr(T_i\ge t)=e^{-\lambda t}\), \(\ell=\log(1/\lambda)\), and \(Q_i=(1-e^{-\lambda}\widehat p_i)^{-1}\). Let \(J=\int \prod_iQ_i\) and \(J_i=\int Q_i^r\), with normalized torus Haar measure. The local denominator expansion and polar integration give
\[
 J=C\ell+O(1),\qquad c_i\ell\le J_i\le C_i\ell
 \tag{3}
\]
for positive constants \(c_i,C_i\). For the \(O(1)\) error, in a fixed small ball replace the denominators by \(\lambda+\tfrac12\xi^\top\Sigma_i\xi\); relative error is \(O(\lambda+|\xi|^2)\), which integrates to \(O(1)\). The radial integral of the replaced product from \(\sqrt\lambda\) to the fixed outer radius differs from its homogeneous \(ds/s\) integral by \(O(\int_{\sqrt\lambda}^1(\lambda/s^2)ds/s)=O(1)\), and the inner ball contributes \(O(1)\). All constants in this section can depend on the fixed walks and \(r\), not on the moment order or sites.

Fix sites \(a_1,\dots,a_m\) in the ball of radius \(M\). Put
\[
 w=\sqrt\ell,\quad
 \delta=\frac{e^{-w}}{2+M},\qquad
 \eta=\frac{w+\log(2+M)}{\ell}.
\]
A list of \(m\) torus arguments is good when all radii are between \(\sqrt\lambda e^w\) and \(\delta\), with each distinct pair of radii having ratio at least \(e^w\) in one direction. Under any of the one-argument densities \(Q_i^r/J_i\) or \(\prod_i Q_i/J\), the mass below or above this annulus is \(O(\eta)\). This follows from the denominator comparability to \(\lambda+s^2\) for \(s=|\xi|\) small, and boundedness outside a fixed ball. The density in \(\log s\) is bounded by \(K/\ell\) on the entire torus: near zero this uses \(s^{2r}(\lambda+s^2)^{-r}\le1\), and away from zero the area of the spherical section of the fundamental cube, times the remaining bounded radial factors, is uniformly bounded. The joint bad probability for any \(m\)-fold product of one of these densities is therefore at most \(K m^2\eta\).

In a weakly ordered moment integral there are \(r\) suffix bases, one per walk, and the \(i\)-th walk contributes the product of \(m\) copies of \(Q_i\) applied to its suffix variables. The phase is \(e^{-{\rm i}\sum \xi_j\cdot a_j}\). The integral of the modulus over the union of the bad-list events is bounded by
\[
 r\,(Km^2\eta)^{1/r}\prod_i J_i^{m/r}.
 \tag{4}
\]
Indeed the suffix maps are unimodular; apply Hölder in its \(r\) factors and put the event indicator in the relevant one. Forced gaps of zero, used to bound time-order overcount in the original nonnegative moment sum, omit one factor and cost at most \(K^m\ell^{m-1/r}\) per choice of a tied gap and of the list orders. There are at most \(rm(m!)^r\) such choices.

For a good first list \(u=(u_1,\dots,u_m)\), each argument in any other suffix basis is a linear combination of the \(u\)'s with coefficients in \(\{-1,0,1\}\): the coefficients are successive differences of the indicators of one suffix set in the first label order. Its dominant input in radial order approximates it up to sign and relative error at most \(1/(e^w-1)\), by geometric separation, and there is no wrap when \(\ell\) is large. A noninjective dominant-input map gives two comparable radii in another list and is already included in (4). In compatible sectors pair arguments with their dominant inputs. The local denominator expansion then gives a \(1+O(e^{-w})\) error per factor (the quadratic forms have uniformly positive lower eigenvalues), and \(|\xi_j|\le2\delta\) in the inverse first suffix basis. Thus the Fourier phase differs from one by at most \(2mM\delta\). Together the pointwise compatible integrand differs from \(\prod_{j=1}^m\prod_i Q_i(u_j)\) by relative \(O(rm e^{-w})\) whenever \(m\log(2+m)=o(\log\ell)\).

The comparison integrates over all compatible first-list good sectors, including when a matched list clips an annulus endpoint. The only omitted domain is contained in the union bounded in (4). Under the comparison product the mass of any particular radial order with a good list is \(J^m/m!\) times \(1+O(m^2\eta)\), by exchangeability. The compatible count from the critical Gamma theorem, summed over list orders, is thus the same exact coefficient
\[
 \mu_m=\theta^{-m}\frac{\Gamma(m+\theta)}{\Gamma(\theta)},\qquad\mu_m\ge1 .
\]
All exceptional integrals together, after division by \(J^m\), are bounded using (3)–(4) and the tie count by \((m!)^r K_0^m\,K_1 r\,\{(m^2\eta)^{1/r}+m\ell^{-1/r}\}\) for constants \(K_0,K_1\). This tends to zero when \(m\log(2+m)=o(\log(1/\eta))\). The compatible-region relative errors tend to zero too. Replacing \(J^m\) by \((C\ell)^m\) changes the result by \(1+o(1)\) by (3), since \(m/\ell\to0\). We have proved, uniformly for every such list of sites,
\[
 {\mathbb E}\prod_{j=1}^m L_\lambda(a_j)
   =(C\ell)^m\mu_m(1+o(1)).
 \tag{5}
\]
In particular, summing over a finite target in the ball and dividing by its cardinality to power \(m\) gives (5) for the \(m\)-th power of the target's average count. Positivity of \(\mu_m\) and the uniform error allow this even when the sites repeat.

## 2. Deterministic horizons and the sharp log tail

Let \(H=\log n\). Compare the deterministic box using geometric horizons with parameters \(\lambda_\pm=n^{-1}\exp(\mp\sqrt H)\), so that their logarithmic scales are \(\ell_\pm=H\pm\sqrt H\). For \(\lambda_+\), the event that all horizons reach \(n\) has probability \(\exp(-r e^{-\sqrt H})\to1\), and is independent of the deterministic count. It gives an upper moment bound by the \(\lambda_+\) moment divided by that probability. For \(\lambda_-\), the event that some horizon exceeds \(n\) has probability at most \(r\exp(-e^{\sqrt H})\). Apply Cauchy–Schwarz to its discarded moment, with the geometric \(2m\)-th moment. The ratio of the square root of that full moment to the main \(m\)-th moment is at most \(e^{O(m\log(2+m))}\), by (5) at \(m,2m\); the discarded probability kills it. All \(o(1)\) bounds hold under \(m\log(2+m)=o(\log(1/\eta_n))\), since \(\eta\) with either \(\ell_\pm\) is asymptotic to \(\eta_n\). Finally \((\ell_\pm/H)^m=1+o(1)\). For \(Z_n=L_n(A_n)/(C|A|H)\) this proves
\[
 {\mathbb E} Z_n^m=\mu_m(1+o(1))
 \tag{6}
\]
in the same growing-order regime, uniformly in the stated spatial envelope.

Take \(b=b_n\). An upper bound in (1) follows from \(m=\lfloor\theta b\rfloor\), power Markov, and Stirling's formula applied to (6). For the lower bound, fix \(0<\varepsilon<1\), take \(m=\lceil(1+\varepsilon)\theta b\rceil\), and use the probability measure with density \(Z_n^m/{\mathbb E}Z_n^m\). Its first two moments, from (6) at \(m,m+1,m+2\), give \(Z_n/b\to1+\varepsilon\) in probability under this measure: the limiting second moment is \((1+\varepsilon)^2\). Hence
\[
 \Pr\{Z_n\ge b\}
 \ge {\mathbb E}Z_n^m\,((1+2\varepsilon)b)^{-m}(1-o(1)).
\]
Stirling and then \(\varepsilon\downarrow0\) give the lower log rate \(-\theta\), as asserted. The bounds remain uniform over the moving target envelopes.

## 3. Upper and lower almost-sure bounds

For the upper bound, fix \(\rho>1\), take \(n_k=\lfloor\exp(\rho^k)\rfloor\), and set \(b_k=(1+\varepsilon)\theta^{-1}\log\log\log n_k\) with \(\varepsilon>0\). For a fixed \(A\) the hypotheses of (1) hold, and the probabilities of exceeding this threshold are \(k^{-(1+\varepsilon)+o(1)}\). Borel–Cantelli, monotonicity of the box counts between successive \(n_k\), and \(\log n_{k+1}/\log n_k\to\rho\) yield the upper constant \(\rho(1+\varepsilon)/\theta\). Let \(\rho\downarrow1\) and \(\varepsilon\downarrow0\) along countable sequences.

For the lower bound fix \(0<\varepsilon<1\) and \(1<\gamma<1/(1-\varepsilon)\). Set \(n_k=\lfloor\exp(\exp(k^\gamma))\rfloor\), \(h_k=n_k-n_{k-1}\), and use only the time sub-box \([n_{k-1},n_k]^r\). Conditional on all walks up to \(n_{k-1}\), its count is that of fresh independent walks on the box of size \(h_k\), with \(A\) translated by \(-\sum_i S^i_{n_{k-1}}\). Since the steps are bounded, its spatial envelope can be taken as \(M_k=K(1+n_{k-1})\), deterministically. Now \(\log h_k\sim\log n_k\) and
\[
 \log\log\log h_k=\gamma\log k+o(1),\qquad
 \log(1/\eta_{h_k})=(\gamma+o(1))\,k^{\gamma-1}
\]
for that envelope. The second relation follows from \(\log M_k\sim\exp((k-1)^\gamma)\), which dominates \(\sqrt{\log h_k}\), and \(k^\gamma-(k-1)^\gamma\sim\gamma k^{\gamma-1}\). Thus (1) applies uniformly to \(b_k=(1-\varepsilon)\theta^{-1}\log\log\log h_k\), and the conditional hitting probability of the corresponding count threshold is at least \(k^{-\gamma(1-\varepsilon)+o(1)}\). This deterministic lower bound has divergent sum. The exceedance events belong to the joint filtration at \(n_k\), so conditional Borel–Cantelli gives infinitely many of them almost surely. The sub-box counts are bounded above by the full-box counts, and their logarithmic normalizers are asymptotically equal. Letting \(\varepsilon\downarrow0\) along a countable sequence proves (2); a final countable intersection covers all \(A\). \(\square\)
