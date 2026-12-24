# The full real subtree-power fluctuation transition in critical beta-splitting trees

**Targets and prior.** In the notation of [Aldous–Janson II, §6.2, Open Problem 16](https://arxiv.org/pdf/2303.02529v3#page=56), write \(S_n(p)=\sum_{v\ {\rm internal}}|v|^p\) for the discrete critical beta-splitting tree. This companion to the first-order subtree-power theorem gives the centered limit at every real exponent, with a Gaussian/non-Gaussian threshold at \(p=1/2\) and a different critical logarithm there. The \(p=1\) non-Gaussian Sackin-index law was previously obtained by [Z. He](https://doi.org/10.5281/zenodo.25025960) and independently by [Y. Shmalo](https://doi.org/10.5281/zenodo.24237789), as recorded in [Schubr, Remark 1.6](https://research.luminaryoddities.org/LO-2026-0590/v/4/files/BalanceIndicesBetaSplitting.pdf). We recover it as part of the uniform fluctuation theorem. Its leading variance and the quantitative edge-height correlation conjectured by [Aldous–Pittel immediately after Theorem 1.6, published p. 161](https://www.stat.berkeley.edu/users/aldous/Papers/AAP2112.pdf#page=4) are **not** new: the sharper variance expansion of [Svihla–Lladser, May 2026, Theorem 2.1 (10)](https://link.springer.com/article/10.1007/s11538-026-01655-x) directly implies both. The individual leaf-height CLT and known fringe CLTs of [Brandenberger–Chin–Mossel](https://arxiv.org/abs/2505.24821) are different from these additive tree-wide limit laws. Their discussion after (1.7) also gives the real subcritical first-order mean. A targeted search, including the author's [December 2026 status bibliography](https://www.stat.berkeley.edu/~aldous/beta_bibliography.pdf), found no exact prior for the full real transition and joint exponent-family theorem. No assertion is made here about nonreal exponents.

Put \(a=6/\pi^2\), \(\kappa(p)=\psi(p)-\psi(1)\) for \(p>0\), and \(m_n(p)=\mathbb E S_n(p)\). For real \(p\), put \(v_m(p)=\operatorname{Var}_{i\sim q_m}(m_i(p)+m_{m-i}(p))\), where \(q_m(i)=m/[2H_{m-1}i(m-i)]\). Under the common fragmentation coupling used in the first-order theorem:

* For \(p<1/2\), \((S_n(p)-m_n(p))/\sqrt n\) tends to a centered Gaussian with variance \(a\sum_{m\ge2}H_{m-1}v_m(p)/[m(m-1)]\), strictly positive except for the deterministic case \(p=0\).
* For \(p=1/2\), the scale is \(\sqrt{n(\log n)^3}\), and the centered Gaussian variance is \(a(\pi-4\log2)/(12(\log2)^2)\).
* For \(1/2<p<1\), \((S_n(p)-m_n(p))/(n^p\log n)\) converges to \(\kappa(p)^{-1}W_p\), with \(W_p\) the terminal power-sum fragmentation martingale specified below. The limit is non-Gaussian, and its variance is
\[
 \frac{\int_0^1 [u^p+(1-u)^p-1]^2\,du/[2u(1-u)]}
      {\kappa(p)^2\kappa(2p)}.
\]
* For \(p=1\) (prior law recovered), the scale is \(n\log n\), and the limit is \(aW_{\rm ent}\), with the terminal entropy martingale specified below. It is non-Gaussian, with variance \(a^2(2\zeta(3)-\zeta(2))\). For clarity, the already implied correlation consequence for two distinct uniformly chosen leaves with edge-heights \(L_n^{(1)},L_n^{(2)}\),
\[
 \operatorname{Corr}(L_n^{(1)},L_n^{(2)})
 \sim \frac{3\zeta(2)(2\zeta(3)-\zeta(2))}{2\zeta(3)\log n}. \tag{1}
\]
* For \(p>1\) the centered limit at scale \(n^p\log n\) is \(Y_p-\kappa(p)^{-1}\), from the first-order theorem; this case is recalled only to state the entire diagram.

The Gaussian limits also have moment convergence; the fragmentation limits for \(1/2<p\le1\) hold in every finite \(L^q\) in the common coupling.

## 1. Mean profiles and split variances

We use three properties established in the companion first-order theorem, with the same notation. The fixed-size moment law used here also follows directly from [Brandenberger–Chin–Mossel, Corollary 1.4 and Lemmas 4.1–4.2](https://arxiv.org/pdf/2505.24821v3#page=4). The finite restrictions of the conservative binary fragmentation with symmetric dislocation measure \(\nu(du)=du/[2u(1-u)]\) have visible rate \(H_{m-1}\) and split law \(q_m\) in an \(m\)-block. Their internal size counts satisfy the fixed-size law \(N_n(m)/n\to aH_{m-1}/[m(m-1)]\) in \(L^1\) and the weighted first-order laws stated there. Finally, the tagged potential decomposition is \(\Upsilon(dp)=a\,dp/p+p\omega(dp)\) for a finite positive \(\omega\) on \([0,1]\). In particular [Aldous–Janson IV (5.3)](https://arxiv.org/pdf/2412.12319#page=12) gives, for \(b<1\) real,
\[
 \frac{m_n(b)}n
 =a\sum_{m=2}^n\frac{H_{m-1}m^{b-1}}{m-1}
 +\int x\,\mathbb E[H_Z(1+Z)^{b-1}]\,\omega(dx),
 \qquad Z\sim\operatorname{Bin}(n-1,x). \tag{2}
\]
Let \(\mu_b\) be the infinite series in (2). As in the companion proof, for any \(\max(b,0)<\theta<1\),
\[
 m_n(b)=\mu_b n+O(n^\theta). \tag{3}
\]
Indeed the series tail after multiplication by \(n\) is \(O(n^b\log(n+1))\), and the residual is \(O(n^\tau)\) by \(H_Z(1+Z)^{b-1}\le C(1+Z)^{\tau-1}\) with \(\max(b,0)<\tau<\theta\) and the binomial inverse-moment bound. That bound, \(\mathbb E(1+Z)^{-d}\le C_d(1+nx)^{-d}\) for every \(d>0\), follows by splitting at half the mean and using a Chernoff bound on the small side.

For \(0<p<1\), set \(e_m=m_m(p)-\mu_p m\). Formula (2) gives
\[
 \frac{e_m}{m^p\log m}\longrightarrow \eta_p:=\frac1{\kappa(p)},\qquad
 |e_m|\le C m^p\log(m+1),\qquad
 |e_{m+1}-e_m|\le C m^{p-1}\log(m+1). \tag{4}
\]
For the first limit the series tail divided by \(m^{p-1}\log m\) tends to \(a/(1-p)\). The residual in (2) under this scaling tends to \(\int x^p\omega(dx)\): at each \(x>0\), the binomial law of large numbers and its lower-tail bound give the integrand limit \(x^p\), and \(H_Z\le C\log(m+1)\) and the inverse-moment bound dominate by \(C x^p\). The potential identity
\[
 1/[\psi(w+1)-\psi(1)]=a/w+\int x^{w+1}\,\omega(dx)
\]
extends from \(w>0\) to \(-1<w<0\) by analyticity after canceling the simple pole at 0; the digamma difference has no zero on that interval by its defining series. This proves the claimed constant. For the finite difference in (4), differencing \(m\) times the series tail costs \(O(m^{p-1}\log(m+1))\). In the residual couple the two binomials by adding \(\mathrm{Ber}(x)\). With \(f(k)=H_k(1+k)^{p-1}\), use \(|f(k+1)-f(k)|\le C(1+k)^{p-2}\log(k+2)\). Thus the difference is bounded by a constant times
\[
 \log(m+1)\int [x(1+mx)^{p-1}+m x^2(1+mx)^{p-2}]\,d\omega(x)
 \le C m^{p-1}\log(m+1).
\]
The bound on \(e_m\) also follows from the first limit, adjusting finitely many terms.

The one-split centered increment is
\[
 D_{m,p}(i)=m_i(p)+m_{m-i}(p)-m_m(p)+m^p . \tag{5}
\]
It has mean zero, by the additive recurrence. For \(0<p<1\), (4) bounds the uncentered difference \(e_i+e_{m-i}-e_m\), for \(i\le m/2\), by \(C i^p\log(m+1)\). On compact subintervals of \(i/m\in(0,1)\), after division by \(m^p\log m\) that difference tends uniformly to \(\eta_p g_p(i/m)\), where \(g_p(u)=u^p+(1-u)^p-1\). Its squared mean under \(q_m\), divided by \(m^{2p}\log m\), therefore tends to \(\eta_p^2 \int g_p^2\,d\nu\). For the boundary Riemann-sum tail use \(q_m(i)\le C/(i H_{m-1})\) and \(\sum_{i\le \epsilon m}i^{2p-1}\le C(\epsilon m)^{2p}\); the other boundary is symmetric. The centering subtracts exactly \(m^{2p}\) from that squared mean, hence is negligible. We have proved, also with uniform upper and jump bounds,
\[
 v_m(p)\sim \eta_p^2 m^{2p}\log m\int g_p^2\,d\nu,\qquad
 v_m(p)\le C m^{2p}\log(m+1),\qquad
 |D_{m,p}(i)|\le C m^p\log(m+1). \tag{6}
\]

At \(p=1\), the uniform tag height mean expansion [Aldous–Pittel, Theorem 1.2](https://arxiv.org/pdf/2302.05066#page=3) gives \(m_m(1)=m[(a/2)(\log m)^2+b\log m+O(1)]\) for a fixed \(b\). Its uncentered split difference is \(a m\log m\,g_{\rm ent}(i/m)+O(m)\) uniformly, with \(g_{\rm ent}(u)=u\log u+(1-u)\log(1-u)\), because the terms \(u(\log u)^2\) are bounded. This entropy kernel is \(O(u(1+|\log u|))\) at zero and symmetric. The same Riemann-sum argument applies; the squared \(O(m)\) error and its cross term are negligible compared with \(m^2\log m\). Thus (6) holds for \(p=1\) with \(\eta_1=a,\ g_1=g_{\rm ent}\) in that formula only.

## 2. Gaussian cases and the critical logarithm

Exposing the discrete genealogical tree in depth-first order gives a martingale sum of (5), equal at the end to \(S_n(p)-m_n(p)\); its predictable bracket is \(\sum_{v\ {\rm internal}}v_{|v|}(p)\). For \(p<1/2\) choose \(\max(p,0)<\theta<1/2\) in (3). Then the jumps are bounded by \(C m^\theta\) and \(v_m(p)\le C m^{2\theta}\). The normalized bracket converges in \(L^1\) to the claimed series: first truncate at fixed sizes, use the fixed-size fringe law, then bound the expected discarded tail by \(C n^{-1}\sum_{m>M}m^{2\theta}N_n(m)\), whose limiting expectation tends to zero by the companion first-order theorem at \(2\theta<1\). The normalized jumps tend to zero deterministically, hence the martingale CLT applies. For \(p\ne0\) the two possible next mean sums at a size-4 clade differ by \(3^p-2^p\) (use \(m_2(p)=2^p,\ m_3(p)=2^p+3^p\)), so its variance contribution is positive. At \(p=0\) the total is \(n-1\).

At \(p=1/2\) we need the weighted count
\[
 \frac1{n(\log n)^3}\sum_v |v|\log |v|\ \longrightarrow\ \frac a3
 \quad\text{in all finite }L^q. \tag{7}
\]
It is the conditional average of \(\sum\log m\) over ancestral clades \(m\) of a uniform tag. In continuous time let \(K_n(t)\) be its current clade size. In the exchangeable construction at fixed \(t\), conditional on the tagged logarithmic subordinator \(\xi_t\), \(K_n(t)-1\) is \(\operatorname{Bin}(n-1,e^{-\xi_t})\). Here \(\xi_t/t\to\Phi'(0)=\zeta(2)\) almost surely and \(\mathbb E e^{-\xi_t}=e^{-t}\), by the tagged dislocation intensity. With \(L=\log n\), the binomial bound and this law of large numbers give \(\log K_n(Lu)/L\to(1-\zeta(2)u)_+\) in probability at each fixed \(u\). In detail, if \(1-\zeta(2)u>0\) the binomial mean grows like \(n^{1-\zeta(2)u+o(1)}\); if the coefficient is nonpositive, any fixed positive power of \(n\) is larger than the count with probability tending to one, by conditional Markov's inequality. The ratios are bounded by 1. On the tail in scaled time, \(\mathbb P(K_n(Lu)>1)\le(n-1)e^{-Lu}\), so integrating any fixed root of this bound from \(U>1\) gives a vanishing bound. The tagged split compensation for its \(\log m\) toll is
\[
 L^{-3}\int_0^\infty H_{K_n(t)-1}\log K_n(t)\,dt
  \ \longrightarrow\ \int_0^\infty(1-\zeta(2)u)_+^2\,du=a/3
\]
in all finite \(L^q\), by the compact-time bounded convergence and tail just proved. Its unnormalized jumps are at most \(L\), so its optional bracket is at most \(L\) times the total unnormalized toll. The same martingale moment inequality as in the companion yields an \(O_{L^q}(L^2)\) clock-removal error, negligible relative to \(L^3\). Conditional Jensen proves (7).

For \(p=1/2\), (6) and (7) give bracket asymptotic \((a/3)\eta_{1/2}^2\int g_{1/2}^2\,d\nu\) at squared scale \(n(\log n)^3\), uniformly discarding finitely many small sizes. Normalized jumps are \(O((\log n)^{-1/2})\), giving the CLT. Using \(\eta_{1/2}=-1/(2\log2)\) and
\[
 \int_0^1 g_{1/2}(u)^2\,\nu(du)
   =\int_0^1\frac{du}{(1+\sqrt u)(1+\sqrt{1-u})}
   =\pi-4\log2
\]
gives the constant in the statement. For the last equality set \(u=\sin^2 t\); expand \(\sin t\cos t/[(1+\sin t)(1+\cos t)]\), and integrate the product reciprocal by \(z=\tan(t/2)\).

For both Gaussian cases the normalized brackets are bounded in every finite moment (use the companion at \(2\theta\) and (7), respectively), and the normalized jumps are uniformly bounded. This implies uniform moments of the normalized martingale sum: if \(U\) is its optional bracket and \(V\) its predictable bracket, the martingale \(U-V\) has optional bracket bounded by a constant times \(U\), since its conditional-mean-compensated jump at each step has squared size at most a constant times the sum of the actual and predicted squared increments. More explicitly, for a normalized jump \(d\) bounded by \(C\), \((d^2-\mathbb E_{\rm past}d^2)^2\le 2C^2(d^2+\mathbb E_{\rm past}d^2)\). The moment inequality yields \(\|U\|_q\le\|V\|_q+C_q(\|U\|_q+\|V\|_q)^{1/2}\), giving a uniform bound, and a second application gives uniform moments of the sum. This proves moment convergence.

## 3. Fragmentation limits and the edge-height correlation

Use \(P_i(t)\) for limiting block masses, \(X_p(t)=\sum_i P_i(t)^p\), and \(E(t)=\sum_i P_i(t)\log P_i(t)\). For \(1/2<p<1\) and for the entropy endpoint define respectively
\[
 W_p(t)=X_p(t)-1+\kappa(p)\int_0^t X_p(s)\,ds,\qquad
 W_{\rm ent}(t)= E(t)+\zeta(2)t. \tag{8}
\]
They are compensated Poisson split martingales with jumps \(x^p g_p(u)\), or \(x g_{\rm ent}(u)\), respectively. The integrable first-jump kernels give the indicated drifts (\(\int g_p\,d\nu=-\kappa(p)\), \(\int g_{\rm ent}\,d\nu=-\zeta(2)\)). For \(0<p<1\), the sum \(X_p(t)\) is integrable on each bounded time interval: the tagged block formula gives \(\mathbb E X_p(t)=\mathbb E e^{(1-p)\xi_t}=e^{-\kappa(p)t}\); the Lévy exponential moment is finite since \(p>0\). This also controls entropy and squared logarithms, by \(x|\log x|^j\le C_{p,j}x^p\) for \(j=1,2\). The generator calculations can equivalently be obtained by truncating small dislocations, since the absolute first-jump integrals on compact times are finite. The predictable bracket density in (8) is \(\int g_p^2\,d\nu\) times \(X_{2p}(t)\), with \(p=1,\ g_p=g_{\rm ent}\) at the endpoint. Its integral in expectation is finite since \(\mathbb E X_{2p}(t)=e^{-\kappa(2p)t}\). Write \(W_p,W_{\rm ent}\) for the \(L^2\) terminal values.

For the finite restriction let \(\mathcal M_{n,p}(t)\) sum the increments (5) at its visible split times by \(t\), normalized by \(n^p\log n\). It telescopes exactly:
\[
 (n^p\log n)\mathcal M_{n,p}(t)
 =\sum_{\text{current blocks }B}m_{|B|}(p)-m_n(p)
   +\sum_{\text{visible splits by }t}|B_{\rm parent}|^p . \tag{9}
\]
Singletons are included in the current-block sum with \(m_1=0\). For \(1/2<p<1\), (4) and the paintbox frequencies show convergence of the first difference after normalization to \(\eta_p(X_p(t)-1)\); the linear \(\mu_p\)-terms cancel exactly. To control small block tails in \(L^1\), use the exchangeable paintbox at this fixed time conditional on the *ranked* masses (with tied categories independently labelled), not on the order of first appearances of labels: each category of mass \(x\) has a binomial sample count, and Jensen bounds the expectation of its empirical \(p\)-power by \(x^p\). The sum of the limiting powers is integrable for fixed time, as just noted. The same estimates on compact time intervals give convergence in \(L^1\) of the normalized compensator of the last term to \(\int_0^t X_p(s)ds\): blockwise \(H_{m-1}/\log n\to1\) at each positive limiting mass, with uniformly bounded rate ratios, and the singletons have rate zero. The clock-removal martingale has squared jumps summing in expectation to \(O_t(\log n)\) at scale \(n^{-p}\), by the visible compensator of the \(2p\)-power toll. Division by \(\log n\) makes it vanish. Using \(\eta_p\kappa(p)=1\), (9) converges in probability to \(\eta_p W_p(t)\).

At \(p=1\), expand \(m_m(1)\) from §1 with \(m=nx\). The \(n(\log n)^2\) and \(n\log n\) common terms cancel, leaving \(a\sum_B x_B\log x_B\) after division by \(n\log n\). The terms with \(x_B(\log x_B)^2\) are \(o_{L^1}(1)\) after this division, and the entropy converges by the previous paintbox-tail argument with any exponent in \((0,1)\). The compensation of the normalized split toll tends to \(\int_0^t\sum_iP_i(s)\,ds=t\) and its martingale error vanishes as before. This gives \(a E(t)+t=aW_{\rm ent}(t)\).

The tails of these finite martingales are uniformly negligible: from (6) their normalized predictable bracket density is at most
\[
 C\sum_{|B|\ge2}(|B|/n)^{2p},
\]
since \(H_{m-1}\log(m+1)\le C(\log n)^2\). The two-tag survival bound of the companion, with \(2p>1\), makes its expected integral beyond \(t\) exponentially small uniformly in \(n\). Thus the terminal martingales converge in probability to the displayed terminal limits. Their full brackets are bounded in every finite \(L^q\) by the same two-tag integrated estimate, and jumps are uniformly bounded by (6). The moment argument at the end of §2 applies (in continuous time the optional bracket compensator is continuous, so its compensated squared jumps have bracket bounded by a constant times the optional bracket itself). This improves convergence to every finite \(L^q\). Formula (8) gives the variance coefficients by taking the expected bracket; in particular
\[
 \int_0^1 g_{\rm ent}(u)^2\,\nu(du)
 =\int_0^1\frac{u\log^2 u}{1-u}\,du
   +\int_0^1\log u\log(1-u)\,du
 =2\zeta(3)-\zeta(2).
\]
The first integral is \(2(\zeta(3)-1)\) by a geometric expansion, and the second is \(2-\zeta(2)\) by differentiating the beta integral (or its power series).

For (1), an alternative derivation of the leading coefficient already implicit in Svihla–Lladser's sharper result, the average hop height of the tree is \(S_n(1)/n\), so its variance is asymptotic to \(a^2(2\zeta(3)-\zeta(2))(\log n)^2\). Conditional on the tree, sampling two distinct leaves gives negative covariance equal to minus the empirical population variance divided by \(n-1\). Its expected magnitude is at most \(\operatorname{Var}(L_n)/(n-1)\), negligible on the \((\log n)^2\) scale by [Aldous–Pittel Theorem 1.2](https://arxiv.org/pdf/2302.05066#page=3), which gives \(\operatorname{Var}(L_n)\sim 2\zeta(3)(\log n)^3/[3\zeta(2)^3]\). Combining these identities proves (1).

## 4. Why the terminal laws here cannot be Gaussian

Let \(W(t)\) be either martingale in (8), \(r=p\) or \(r=1\) its mass exponent, \(g=g_p\) or \(g_{\rm ent}\) its nonzero one-sign split kernel, and \(\sigma^2=\operatorname{Var}(W(\infty))>0\). By homogeneity and the fragmentation branching property, conditional on the state and history at time \(t\) the remainder is a sum of independent copies of \(W(\infty)\) multiplied by current \(P_i(t)^r\). This splitting identity follows first for a bounded further time using (8) and preservation of mass, then in \(L^2\) by the bracket bound; the conditional series is square summable.

If the terminal law were centered Gaussian, for every real \(v\) the process
\[
 Z_t=\exp\{vW(t)+v^2\sigma^2 X_{2r}(t)/2\}
\]
would be the conditional expectation of \(e^{vW(\infty)}\), hence a martingale. Take \(v\) of sign opposite to \(g\), and put \(d_{2r}(u)=1-u^{2r}-(1-u)^{2r}\ge0\). On a short fixed time interval \(Z_t\) is bounded: for \(p<1\), \(X_p(t)\) is nondecreasing, so \(W_p(t)\ge(1-|\kappa(p)|t)X_p(t)-1\), and \(v<0\); for entropy \(E(t)\le0\) gives \(W_{\rm ent}(t)\le\zeta(2)t\), and \(v>0\). The split drift of \(Z_t/Z_{t-}\) is the sum over masses \(x=P_i(t-)\) of
\[
 \int [e^{v x^r g(u)-v^2\sigma^2 x^{2r}d_{2r}(u)/2}-1-vx^r g(u)]\,\nu(du).
\]
The absolute integrand is bounded by \(C_v x^{2r}(g(u)^2+d_{2r}(u))\), using both exponent terms nonpositive. These bounds are integrable and sum uniformly. As \(t\downarrow0\) the largest fragment tends to one, the rest of the \(2r\)-power mass tends to zero, and \(W(t)\to0\). Dividing the expected drift integral by elapsed time and taking this limit forces the displayed drift for the sole mass \(x=1\) to vanish. But with \(s=|v|\) it equals
\[
 s\int |g|\,d\nu
 -\int (1-e^{-s|g|-s^2\sigma^2 d_{2r}/2})\,d\nu.
\]
The second term is \(O(\log s)\) as \(s\to\infty\): near either endpoint the two kernels are \(O(u^\gamma)\) for some \(\gamma>0\) in the distance \(u\) to that endpoint; integrate the exponent bound on \(u<s^{-A}\) for \(A>2/\gamma\), and bound the remainder by 1 against \(\nu\). The first term is strictly positive and linear in \(s\). This contradiction excludes Gaussian terminal laws throughout \(1/2<p\le1\).