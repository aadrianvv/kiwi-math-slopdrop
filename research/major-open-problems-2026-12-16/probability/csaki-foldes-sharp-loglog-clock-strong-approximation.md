# Strong approximation for finite-mean anisotropic walks, with a sharp loglog threshold

Research manuscript, 19 December 2026 UTC.

Let \(C=(C_1,C_2)\) be the planar anisotropic walk from the origin with probabilities \(p_j\) to each vertical neighbor and \(1/2-p_j\) to each horizontal neighbor in row \(j\), where \(0<p_j\le1/2\). Put \(\mu_j=(2p_j)^{-1}\), fix finite \(\gamma_\pm\ge1\), and set
\[
  D_\pm(r)=\sum_{j=1}^r(\mu_{\pm j}-\gamma_\pm),\qquad
  \ell(r)=\log\log(e^e+r).
\]
For independent standard Brownian motions \(W_1,W_2\), let
\[
 G(s)=\int_0^s(\gamma_+{\bf1}_{W_2(u)\ge0}+\gamma_-{\bf1}_{W_2(u)<0})\,du,\qquad
 Z(t)=(W_1(t-G^{-1}(t)),W_2(G^{-1}(t))).
\]
The following hold.

* **Power rate.** If \(D_\pm(r)=O(r^{1-\eta})\), \(0<\eta\le1\), there is a coupling of \(C,Z\) such that, for every \(\epsilon>0\),
\[
 \sup_{0\le t\le n}|C(t)-Z(t)|=O(n^{1/2-\eta/4+\epsilon})\quad\text{a.s.}       \tag{1}
\]
Here \(C(t)\) is linearly interpolated. The power is optimal uniformly in this class, including when both means are one.
* **Sharp sufficient discrepancy at the LIL scale.** If \(D_\pm(r)=o(r/\ell(r))\), the same coupling has uniform error \(o(\sqrt{n\log\log n})\) almost surely. Therefore the exact [two-mean functional Strassen set](csaki-foldes-unequal-mean-anisotropic-strassen-law.md) still holds, with the faster horizontal side used on the limit interface. If both means are one, the normalized cluster set is instead explicitly \(\{(0,y):y(0)=0,\ y\ {\rm AC},\ \int_0^1\dot y^2\le1\}\), directly from \(Z=(0,W_2)\).
* **Failure at big-O.** For any prescribed pair \(\gamma_\pm\ge1\), write \(a_*=1-1/\max(\gamma_\pm)\). For every \(\sqrt{a_*}<z<1\), one can choose positive \(p_j\) uniformly bounded away from zero, with \(D_\pm(r)=O(r/\ell(r))\), such that
\[
          \limsup_n \frac{C_1(n)}{\sqrt{2n\log\log n}}\ \ge z\qquad\text{a.s.} \tag{2}
\]
If both means are strictly bigger than one the horizontal probabilities can also be bounded away from zero. These examples are recurrent. They contradict both the corresponding canonical strong approximation at LIL scale and the prescribed functional cluster set; the latter's largest horizontal endpoint is only \(\sqrt{a_*}\). Thus neither bare finite means nor recurrence suffices for that approximation.

**Original scope and priority.** [Csáki–Földes (2024), §3, Theorem 7, Remark 2 and Question 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC11675976/) asks to generalize the approximation without \(1<\max(\gamma_\pm)<\infty\), highlighting the finite-mean case including both means one, then suggesting recurrence alone. Part (1) proves the finite-mean power-discrepancy version, including the missing joint degeneracy at its displayed scale; it does not claim a universal finer horizontal limit when both means are one. It improves \(5/8-\eta/4\) to \(1/2-\eta/4\) on the common scope of [their 2022 Theorem 1.1](https://arxiv.org/pdf/2108.09854#page=4), using the clock in the [published correction](https://doi.org/10.1007/s10959-022-01213-w). The earlier periodic rate \(1/4+\epsilon\), the classical comb exponent at \(\eta=1\), and the earlier one-coordinate weak approximation under bare means of [Heyde–Westcott–Williams (1982)](https://doi.org/10.1007/BF01012611) and [Horváth (1998)](https://doi.org/10.1239/jap/1032192563) are distinct. The loglog threshold is a strengthening and sharp limitation for the separate Question 13 functional result. No assertion here rules out strong approximations with a different, genuinely environment-dependent clock.

## 1. The clock corrector and its fluctuations

Use the usual construction by independent simple symmetric walks \(S_1,S_2\) and geometric variables: conditionally on the entire \(S_2\), take independent \(J_i\), \(i\ge0\), with geometric law on \(\{0,1,\ldots\}\) of parameter \(1/\mu_{S_2(i)}\). These draws are independent of \(S_1\) given \(S_2\). During vertical-skeleton step \(i\), first run \(J_i\) horizontal moves, then one vertical move. Let \(B_m=\sum_{i<m}(1+J_i)\), \(V_N=\max\{m:B_m\le N\}\), \(H_N=N-V_N\). This gives the prescribed transition kernel, by geometric memorylessness, and \(C(N)=(S_1(H_N),S_2(V_N))\). In particular the entire horizontal-step clock is independent of \(S_1\).

Write \(\gamma_{\rm sgn}(x)=\gamma_+\) for \(x\ge0\), \(\gamma_-\) otherwise, and \(b(x)=\mu_x-\gamma_{\rm sgn}(x)\). Choose a function \(f\) with \(f(0)=0\), first differences \(g(x)=f(x+1)-f(x)\) satisfying \(g(-1)=0,\ g(x)-g(x-1)=2b(x)\). This solves \((P_{\rm line}-I)f=b\), where \(P_{\rm line}\) is the nonlazy symmetric vertical skeleton. In either rate regime put \(d(R)=1+\sup_{|x|\le R+2}|g(x)|\). The partial-sum assumptions give respectively
\[
 d(R)=O(R^{1-\eta})\quad\text{or}\quad d(R)=o(R/\ell(R)).
\]
Indeed \(g\) is a signed sum of the \(b\)'s over the corresponding initial interval, with the fixed \(b(0)\) contributing only a constant; both growth envelopes are eventually nondecreasing. Also \(\sup_{|x|\le R}|f(x)|\le R d(R)\).

Let \(M_m=f(S_2(m))-\sum_{i<m}b(S_2(i))\), a martingale whose one-step increment from \(x\) is \(\pm(g(x)+g(x-1))/2\). On dyadic horizons \(n\), stop at the first exit of \([-R_n,R_n]\), where \(R_n=\lceil 4\sqrt{n\ell(n)}\rceil\); the classical LIL guarantees no such exit by \(n\) eventually almost surely. The stopped differences are bounded by \(d(R_n)\). The maximal Azuma inequality bounds the probability that the absolute stopped maximum exceeds \(u\) by \(2\exp[-u^2/(2n d(R_n)^2)]\). In the power case take \(u=C\sqrt{n\log n}\,d(R_n)\). In the little-o case take \(u=\varepsilon n\): \(d(R_n)^2=o(n/\ell(n))\), so the probability is \(\exp[-\omega(\ell(n))]\), summable at \(n=2^k\) since \(\ell(2^k)\sim\log k\). Intersect the almost-sure bounds for all positive rational \(\varepsilon\) in the latter case. The bounds for \(f(S_2(m))\) and monotone interpolation between dyadic horizons then give
\[
 \max_{m\le n}\left|\sum_{i<m}b(S_2(i))\right|=
 \begin{cases}
  O(n^{1-\eta/2+\epsilon})&\text{power case, for every \(\epsilon>0\),}\\
  o(n)&\text{little-o case}.
 \end{cases}                                                       \tag{3}
\]
By choosing \(\epsilon<\eta/2\) in the first case, this also proves \(\sum_{i<n}\mu_{S_2(i)}=O(n)\) almost surely in both cases.

Let \(L_n=\max_{i<n}\mu_{S_2(i)}\) and \(Q_n=\sum_{i<n}\mu_{S_2(i)}^2\). Since \(|b(x)|\le(|g(x)|+|g(x-1)|)/2\), almost surely \(L_n=O((n\ell(n))^{(1-\eta)/2})\) in the power case and \(O(\sqrt n)\) in the little-o case; \(Q_n\le L_n\sum_{i<n}\mu_{S_2(i)}=O(n L_n)\). To justify concentration without ellipticity, the centered geometric log MGF is bounded above by \(C\mu^2\theta^2\) for \(|\theta|\le c/\mu\): before centering its log MGF is \(-\log[\mu-(\mu-1)e^\theta]\), whose second derivative is bounded by \(C\mu^2\) there. Conditional on \(S_2\), the exponential maximal inequality consequently gives
\[
 \mathbb P\!\left(\max_{m\le n}
   \left|\sum_{i<m}(1+J_i-\mu_{S_2(i)})\right|\ge u\,\middle|\,S_2\right)
     \le 2\exp[-c\,\min(u^2/Q_n,u/L_n)] .                         \tag{4}
\]
Choose \(u=n^{(3-\eta)/4+\epsilon}\) or \(u=\varepsilon n\) respectively. For almost every fixed skeleton the right sides are summable on the dyadics, giving the asserted bounds almost surely by conditional Borel–Cantelli and then dyadic interpolation. Since \((3-\eta)/4\le1-\eta/2\), the centered geometric error is no larger in power than (3).

## 2. Brownian sign clock and inversion

Couple \(S_1,S_2\) separately to \(W_1,W_2\) by [Komlós–Major–Tusnády](https://www.renyi.hu/~major/articles/KMT1.pdf), with uniform errors \(O(\log n)\) through \(n\) at integer times. The independent pairs may be sampled before generating the geometric marks from \(S_2\). Almost surely, for large \(n\), a sign difference between \(S_2(\lfloor t\rfloor)\) and \(W_2(t)\) at \(0\le t\le n\) can occur only when \(|W_2(t)|\le n^\delta\), for any fixed \(\delta>0\): combine KMT with the unit-interval Brownian modulus \(O(\sqrt{\log n})\), from reflection, a union bound, and Borel–Cantelli. For \(0<\delta<1/2\), integration of the Gaussian density gives
\[
 \mathbb E\int_0^n{\bf1}_{\{|W_2(t)|\le n^\delta\}}\,dt
      \le C n^{1/2+\delta}.
\]
Markov's inequality at \(n^{1/2+2\delta}\) is summable on the dyadics. Monotonicity in the time and strip radius covers intermediate horizons. Thus the sign-clock discrepancy, uniformly through \(n\), is \(O(n^{1/2+\epsilon})\) for every \(\epsilon>0\). Together with (3)–(4) this proves the respective uniform bounds \(O(n^{1-\eta/2+\epsilon})\) and \(o(n)\) on \(\max_{m\le n}|B_m-G(m)|\).

For every \(N\le n\), \(B_{V_N}\le N<B_{V_N+1}\) and \(V_N\le N\). Since \(G'\in[1,\max\gamma_\pm]\), \(|V_N-G^{-1}(N)|\) is at most \(\max_{m\le n+1}|B_m-G(m)|+\max\gamma_\pm\). Replacing a Brownian time by another within \(O(n^{1-\eta/2+\epsilon})\), uniformly up to \(n\), costs \(O(n^{1/2-\eta/4+\epsilon'})\) for any \(\epsilon'>\epsilon/2\): cover by double intervals of that length and use Gaussian reflection and a union bound on dyadic horizons. With time discrepancy \(o(n)\) the cost is \(o(\sqrt{n\log\log n})\) by the almost-sure equicontinuity of the Strassen-normalized Brownian paths on \([0,1]\). These comparisons apply to both clocks \(V_N,H_N\); noninteger time interpolation is covered by the same unit-interval modulus. This proves both positive assertions.

For sharpness of the power, take \(\mu_j=1+(1+|j|)^{-\eta}\) for \(0<\eta<1\), so \(\gamma_+=\gamma_-=1\). With probability bounded below, the first \(m=\lfloor n/2\rfloor\) vertical-skeleton steps stay in \([-K\sqrt n,K\sqrt n]\), by Kolmogorov's inequality for fixed large \(K\). Throughout this event the first \(m\) independent geometric counts have \(\mathbb P(J_i\ge1\mid S_2)\ge c n^{-\eta/2}\); their sum exceeds \(c' n^{1-\eta/2}\) with conditional probability tending to one by binomial domination. From the clock estimate \(B_m\le n\) with probability tending to one, so \(H_n\) is at least this sum with probability bounded below. Independently of the clock, \(S_1(H_n)\) then has absolute size at least \(c'' n^{1/2-\eta/4}\) with probability bounded below, by \(\mathbb E S_1(k)^2=k,\ \mathbb E S_1(k)^4\le3k^2\) and Paley–Zygmund. For \(\eta=1\) the single-backbone comb already has the classical exponent \(1/4\); the same lower proof uses \(m\)-step vertical local time at 0, whose first moment has order \(\sqrt m\) and second moment \(O(m)\) by the binomial return convolution. The canonical horizontal comparison is identically zero when \(\gamma_+=\gamma_-=1\), so no smaller uniform power is possible. No lower bound is claimed for a fixed nondegenerate pair of means.

## 3. Sharpness of the LIL discrepancy

Fix \(\gamma_\pm,z\) in (2). Choose a finite \(\beta>\max\gamma_\pm\), \(h\) and \(w\) so that
\[
        z<w<\sqrt h,\qquad h<1-1/\beta,
\]
then choose \(0<\delta<\min(1-h,\,1-1/\beta-h)\). Choose \(b>1\) with \(b w^2/h<1\). For all sufficiently large integers \(j\) put \(n_j=\lfloor \exp(j^b)\rfloor\), \(\ell_j^0=\log\log n_j\), \(a_j=\sqrt{2n_j\ell_j^0}\),
\[
   r_j=\lfloor c\,a_j\rfloor,\qquad
   s_j=\lfloor D\sqrt{n_j/\ell_j^0}\rfloor .
\]
Here \(c>0\) will be small and \(D<\infty\) large. Let \(\mu_x=\beta\) on the positive-row bands \([r_j-s_j,r_j+s_j]\cap\mathbb Z\), and \(\mu_x=\gamma_{\rm sgn}(x)\) elsewhere. The bands eventually lie in the positive half-line and are disjoint because \(s_j/r_j=O(1/\ell_j^0)\) and \(r_j/r_{j-1}\to\infty\). Start at a sufficiently large index. For \(r\) at or beyond the start of band \(j\) but before the start of band \(j+1\), the cumulative discrepancy is at most \(C\sum_{i\le j}s_i=O(s_j)=O(r/\ell(r))\), by the rapidly increasing ratios and monotonicity of \(r/\ell(r)\). The negative-side discrepancy is zero. All conductances are bounded under the representation with vertical weights 1 and horizontal weights \(\mu_x-1\); Rayleigh comparison to the full \(\mathbb Z^2\) network gives recurrence on the component of the start, even if a background horizontal weight is zero. This also verifies the ellipticity assertions in the statement.

Consider independent increments on skeleton intervals \((n_{j-1},n_j]\) of \(S_1,S_2\); the following events use only those increments. The old positions \(S_i(n_{j-1})=O(\sqrt{n_{j-1}\log\log n_{j-1}})=o(s_j)\) almost surely, by the classical LIL and \(n_j/n_{j-1}\ge\exp(c_b j^{b-1})\) eventually. At the absolute vertical-skeleton time \(m_j=\lfloor\delta n_j\rfloor\), demand that \(S_2(m_j)-S_2(n_{j-1})\) be within \(s_j/8\) of \(r_j\). The binomial formula and Stirling's estimates give probability at least
\[
      \exp[-(c^2/\delta+o(1))\ell_j^0].
\]
Indeed the number of parity-compatible endpoints has order \(s_j\), and uniformly on that window the mass per endpoint is \(n_j^{-1/2}\exp[-(c^2/\delta+o(1))\ell_j^0]\); the factor \(s_j/\sqrt{n_j}\) costs \(e^{o(\ell_j^0)}\). This is the ordinary binomial moderate-deviation expansion at distances \(O(\sqrt{n_j\ell_j^0})\), with fourth-order error \(O((\ell_j^0)^2/n_j)\). After \(m_j\), demand that the subsequent vertical increments through \(n_j\) stay within \(s_j/4\) of their position at \(m_j\). The additional conditional probability is at least \(\exp[-C\ell_j^0/D^2]\): for the simple walk killed outside \([-k,k]\), the function \(\cos(\pi x/(2(k+1)))\) is a nonnegative eigenfunction bounded by 1, equal to 1 at the origin, with eigenvalue \(\cos(\pi/(2(k+1)))\); use \(k=\lfloor s_j/4\rfloor\). On these two events and eventually in \(j\), the actual vertical skeleton from \(m_j\) through \(n_j\) stays in the \(j\)th band.

For the horizontal skeleton at \(m'_j=\lfloor h n_j\rfloor\), demand that its increment since \(n_{j-1}\) be in \([w a_j,w a_j+\sqrt{n_j}]\), then that its increments from \(m'_j\) through \(n_j\) have absolute maximum at most \((w-z)a_j/4\). The same binomial estimate gives probability at least \(\exp[-(w^2/h+o(1))\ell_j^0]\) for the first event; the second has independent probability \(1-o(1)\) by Kolmogorov's inequality. Eventually the old horizontal position is negligible, so the two events imply \(S_1(i)\ge z a_j\) for every \(m'_j\le i\le n_j\).

Choose \(c\) small and \(D\) large so that \(b(c^2/\delta+C/D^2+w^2/h)<1\). The combined event probabilities consequently have divergent sum, since \(\ell_j^0\sim b\log j\); the events are mutually independent across \(j\) because they concern deterministic disjoint skeleton increment blocks, and the two skeletons are independent. They occur infinitely often almost surely.

It remains to pass from the skeleton events to physical time without an independence assertion about the random clock. Set \(k_j=\lceil(1-h)n_j\rceil\), so \(m_j<k_j\le n_j\) eventually. On the vertical band event, the conditional mean of \(B_{k_j}\) is at least
\[
       m_j+\beta(k_j-m_j)
       \ge[\beta(1-h)-(\beta-1)\delta]n_j-O(1),
\]
which exceeds \(n_j\) by a fixed positive multiple of \(n_j\). Since all \(\mu_x\le\beta\), (4) shows that the probabilities of absolute deviations of that fixed linear size have summable upper bounds, uniformly conditional on the skeleton. Thus almost surely eventually every successful band event gives \(B_{k_j}>n_j\), \(V_{n_j}<k_j\), and \(m'_j\le H_{n_j}\le n_j\). On the infinitely many combined successes, \(C_1(n_j)=S_1(H_{n_j})\ge z a_j\). This proves (2). For any canonical Brownian coupling, the horizontal clock of \(Z(t)\) is at most \(a_*t\), and the maximal Brownian LIL bounds its normalized horizontal limsup by \(\sqrt{a_*}\). Thus (2) also excludes an \(o(\sqrt{n\log\log n})\) canonical coupling, not just a particular choice of the Brownian paths.
