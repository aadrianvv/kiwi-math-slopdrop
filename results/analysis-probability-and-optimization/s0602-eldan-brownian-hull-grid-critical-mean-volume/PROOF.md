# Critical mean volume of a high-dimensional Brownian hull on a time grid

Let \(K_d=\operatorname{conv}\{B(t):0\le t\le1\}\) for a standard Brownian motion in \(\mathbb R^d\), and \(V_d^*=\mathbb E\operatorname{Vol}_d(K_d)\). Let \(L_1,\ldots,L_m\) be independent copies of a fixed positive random variable \(L\) with some finite positive exponential moment, independent of \(B\). Normalize \(\mathbb E L=1\), without loss of generality, and put
\[
 t_j=\frac{L_1+\cdots+L_j}{L_1+\cdots+L_m},\qquad 0\le j\le m,\qquad
 K_{d,m}^{L}=\operatorname{conv}\{B(t_j):0\le j\le m\}.
\]
Define
\[
 w_\ell=\frac{\mathbb E\sqrt{L_1+\cdots+L_\ell}}{\ell},\qquad
 \gamma_L=-\zeta(1/2)+\sum_{\ell=1}^{\infty}
                \bigl(\ell^{-1/2}-w_\ell\bigr)>0.                 \tag{1}
\]
The series converges. If \(d\to\infty\) and \(m/d^3\to\lambda\in[0,\infty]\), then
\[
             \frac{\mathbb E\operatorname{Vol}_d(K_{d,m}^{L})}{V_d^*}
             \ \longrightarrow\ 
             \exp\left(-\frac{\gamma_L}{\sqrt{2\pi\lambda}}\right),
 \tag{2}
\]
with endpoint values zero and one. For the regular deterministic grid \(\gamma_L=-\zeta(1/2)\). For uniform random interior times (exponential spacing law), \(\gamma_L=\sqrt{\pi}\). Likewise, if observations consist of time zero and an independent Poisson process of mean count \(m\) on \([0,1]\), with or without the endpoint 1, the ratio tends to \(\exp(-1/\sqrt{2\lambda})\).

There is also a finite-size comparison: for every fixed \(m\ge d\ge1\), among all exchangeable laws of the \(m\) nonnegative time gaps summing to one, independent of \(B\), **equal gaps uniquely maximize the expected sampled-hull volume**. This maximizes volume over exchangeably ordered gaps, not over arbitrary prescribed nonuniform deterministic grids. At the critical scale, the constant \(\gamma_L\) is nondecreasing under convex order for mean-one spacing laws, and it is strictly bigger than \(-\zeta(1/2)\) for every nonconstant such law.

**Priority and scope.** [Eldan (2014), Theorem 1.3](https://doi.org/10.1214/EJP.v19-2571) proves order-\(d^3\) bounds for how many independent Poisson observations (with times 0 and 1 included) give a fixed positive fraction of the continuous mean volume, and gives the exact finite-dimensional expectation in equation (4.3). The additions are its sharp critical profile, the different regular-grid profile, the normalized iid spacing law including its defect constant, and the finite-size grid comparison under exchangeability. The mean here is normalized by the mean of the continuous hull, not its random realized volume. No relative variance or samplewise volume-ratio conclusion is claimed; Eldan's Question 7.1 is separate. The discrete arguments use the known random-walk hull volume formulas detailed below. A focused search found no matching critical-grid or grid-optimality result.

## 1. The discrete volume sums and the exact grid comparison

Let \(D_d=\mathbb E|\det(g_1,\ldots,g_d)|\), for independent \(N(0,I_d)\) vectors. The continuous mean from Eldan's Theorem 1.1 is, equivalently by the gamma duplication identity,
\[
               V_d^*=\frac{D_d}{d!}\frac{\pi^{d/2}}{\Gamma(1+d/2)}.
 \tag{3}
\]
For the grid with unnormalized gaps \(L_j/m\), the unconditional Brownian increments are iid Gaussian scale mixtures. By [Vysotsky–Zaporozhets (2018), Corollary 2](https://arxiv.org/abs/1506.07827), their expected hull volume is
\[
 \frac{D_d}{d!\,m^{d/2}}\,T_{d,m},
 \qquad T_{d,m}=\sum_{\substack{\ell_i\ge1\\\ell_1+\cdots+\ell_d\le m}}
                                    \prod_{i=1}^{d} w_{\ell_i}.
 \tag{4}
\]
Indeed the disjoint Brownian block increments, conditional on their block durations, are independent Gaussian columns; taking mean absolute determinants multiplies the square roots of the block durations, and dividing by the block sizes is precisely the walk formula.

For exchangeable normalized gaps \(A_1,\ldots,A_m\) the same sum has instead the expectation of the product of the square roots of the joint disjoint block durations, divided by \(\prod_i\ell_i\); independent-copy block durations cannot be used in that model. This is the single-process case of [Bolotin–Zaporozhets (2026), Theorem 3.1](https://arxiv.org/abs/2610.10228), or the exchangeable version obtained by the lifting argument from Vysotsky–Zaporozhets' facet identity. Conditional on the unordered gap values, their entries in the sequence are uniform draws without replacement. They are negatively associated [Joag-Dev–Proschan (1983), Example 3.2(a)](https://doi.org/10.1214/aos/1176346079). Each square root of a block sum is nonnegative increasing on its own coordinates. Repeated application of negative association, followed by Jensen, bounds each product expectation by the product of the individual square-root expectations, then by \(\prod_i\sqrt{\ell_i/m}\). These are the deterministic equal-gap terms. The term \(\ell_1=\cdots=\ell_d=1\) is strictly smaller if the gap values are not all identical: Jensen for a single draw is strict in that case, and the product of the equal-grid means is positive. Integrating the conditional comparison proves exact optimality and uniqueness for \(m\ge d\).

The random total \(T=(L_1+\cdots+L_m)/m\) does not affect (2) when \(m/d^3\to\lambda\in(0,\infty]\). To see this without an inverse-moment assumption, couple conditional Brownian samples in the two grids by \(\widetilde B(u)=\sqrt T\,B(u/T)\), \(0\le u\le T\), with \(B\) independent of the gaps. The raw grid volume is \(T^{d/2}\operatorname{Vol}_d(K_{d,m}^{L})\) in this coupling. Since the latter sampled hull lies in \(K_d\), independently of the gap law in the right-hand factor,
\[
 \frac{|\mathbb E\operatorname{Vol}_d(K_{d,m}^{\rm raw})-
              \mathbb E\operatorname{Vol}_d(K_{d,m}^{L})|}{V_d^*}
       \le \mathbb E|T^{d/2}-1|=o(1).
 \tag{5}
\]
For the last assertion, \(d|T-1|=O_{\mathbb P}(d/\sqrt m)=o_{\mathbb P}(1)\), and \(\mathbb E T^d\le\mathbb E e^{d(T-1)}=\exp(O(d^2/m))\) by the local moment generating function of \(L-1\). This supplies uniform integrability as well as convergence in probability.

## 2. A lattice saddle calculation with moving span

Write \(S_\ell=L_1+\cdots+L_\ell\). Jensen and the identity
\[
 \sqrt{S_\ell}-\sqrt\ell-\frac{S_\ell-\ell}{2\sqrt\ell}
    =-\frac{(S_\ell-\ell)^2}{2\sqrt\ell\,(\sqrt{S_\ell}+\sqrt\ell)^2}
\]
give \(0\le\ell^{-1/2}-w_\ell=O(\ell^{-3/2})\). The summability proves (1); strictness for nonconstant \(L\) follows already at \(\ell=1\). Convex order is preserved under convolution of independent summands, so the concavity of square root also proves the stated monotonicity of \(\gamma_L\).

For \(t>0\) put \(F(t)=\sum_{\ell\ge1} w_\ell e^{-t\ell}\). Then
\[
                         F(t)=\sqrt{\pi/t}-\gamma_L+o(1)
                         \quad(t\downarrow0).
 \tag{6}
\]
For the base weights \(\ell^{-1/2}\), subtract the integral of \(x^{-1/2}e^{-tx}\) on \((0,\infty)\) and compare on each unit interval. The error beyond index \(A\) is bounded by \(A^{-1/2}\) uniformly in \(t>0\), by monotonicity and telescoping. The finite prefix therefore tends to its \(t=0\) value, giving the constant \(\lim_{A\to\infty}(\sum_{\ell\le A}\ell^{-1/2}-2\sqrt A)=\zeta(1/2)\). This constant is negative by the same integral comparison. Adding the absolutely summable defect yields (6).

Take \(t=d/(2m)\), and let \(X_t\) be integer valued with \(\Pr(X_t=\ell)=w_\ell e^{-t\ell}/F(t)\). Write \(S^{(t)}=\sum_{i=1}^d X_{t,i}\) for independent tilted copies and \(\mu_t=\mathbb E(tX_t)\). Exact tilting yields
\[
 T_{d,m}=e^{tm}F(t)^d\,
      \mathbb E\left[e^{-t(m-S^{(t)})}{\bf1}_{\{S^{(t)}\le m\}}\right].
 \tag{7}
\]
We give the local limit because the probability factor here is narrower than a usual central limit window. The law of \(tX_t\) tends in each fixed moment to gamma of shape \(1/2\) and rate 1, by the base-weight Riemann sums and the \(O(\ell^{-3/2})\) defects. In particular its variance tends to \(1/2\), and
\[
                        \mu_t=\tfrac12+O(\sqrt t).
\]
For the rate, \(t\sum_\ell\ell w_\ell e^{-t\ell}=(\sqrt\pi/2)t^{-1/2}+O(\sqrt t)\): the sum for \(\sqrt\ell e^{-t\ell}\) differs from its integral by at most the total variation \(O(t^{-1/2})\) of the unimodal integrand, and the weight defects contribute \(t\,O(\sum_\ell\ell^{-1/2}e^{-t\ell})=O(\sqrt t)\). Use (6).

Let \(\varphi_t(u)=\mathbb E e^{iu X_t}\), \(|u|\le\pi\). For all \(0<|u|\le\pi\), the exponential sum with base weights \(\ell^{-1/2}e^{-t\ell}\) is \(O(|u|^{-1/2})\) uniformly in \(t\): split at \(\lceil1/|u|\rceil\) and use the geometric partial sum bound and summation by parts on the monotone tail. The summable defects satisfy the same bound after increasing the constant. Thus
\[
                            |\varphi_t(u)|\le C\sqrt{t/|u|}.
 \tag{8}
\]
Also \(\varphi_t(tv)\to(1-iv)^{-1/2}\) uniformly on bounded \(v\)-intervals, by the distribution and first-moment convergence of \(tX_t\).

Fourier inversion after \(u=tv/\sqrt d\) now gives the moving-lattice local limit
\[
 \sup_{j\in\mathbb Z}\left|
 \frac{\sqrt d}{t}\Pr(S^{(t)}=j)
       -\frac1{\sqrt\pi}
          \exp\!\left(-\frac{(tj-d\mu_t)^2}{d}\right)\right|\longrightarrow0
 \tag{9}
\]
whenever \(d\to\infty\), \(t\to0\). In detail, the centered characteristic function at fixed \(v\) to power \(d\) tends to \(e^{-v^2/4}\) by uniform third moments and the limiting variance. On \(|v|\le\delta\sqrt d\) it is bounded by \(e^{-c v^2}\) for small fixed \(\delta\), by its Taylor expansion in modulus. On \(\delta\sqrt d\le |v|\le A\sqrt d\) the bound is \(\rho^d\) with \(\rho<1\) for any fixed \(A\), by the uniform gamma characteristic limit there. On the remaining Fourier range use (8) and bound the integral by \(2\sqrt d\int_A^\infty(C/\sqrt v)^d\,dv=o(1)\) for sufficiently large fixed \(A\). This proves \(L^1\) convergence of the centered Fourier integrands, which gives (9) uniformly in the integer index.

For \(m/d^3\to\lambda\in(0,\infty]\), \(t=O(d^{-2})\), so \(tm-d\mu_t=O(d\sqrt t)=O(1)\). Uniformly for \(0\le t(m-j)\le A\) with fixed \(A\), (9) gives \(\Pr(S^{(t)}=j)\sim t/\sqrt{\pi d}\). The part \(t(m-j)>A\) in (7) is \(O(e^{-A}/\sqrt d)\) by the uniform local upper bound and a geometric sum. Summing the main part and then sending \(A\to\infty\) gives the expectation factor in (7) asymptotic to \(1/\sqrt{\pi d}\). Stirling's formula likewise gives
\[
       \frac{\pi^{d/2} m^{d/2}}{\Gamma(1+d/2)}
        \sim \frac{e^{tm}(\sqrt{\pi/t})^d}{\sqrt{\pi d}} .
\]
Thus (3)–(7) yield a volume ratio \(\exp(-\gamma_L d\sqrt{t/\pi}+o(1))\), proving (2) for positive finite \(\lambda\) and at infinity.

At \(\lambda=0\) every normalized exchangeable grid is bounded by the equal-grid mean by §1 (and is zero for \(m<d\)). For a regular grid one can enlarge the step count to a multiple \(m'\) of \(m\) with \(m'/d^3\to\lambda'\) for any fixed \(\lambda'>0\); the grids are nested, so their hull volumes compare samplewise. Apply the positive-\(\lambda'\) result and then let \(\lambda'\downarrow0\). This proves the zero endpoint without assuming a monotone ordering of nonnested regular grids.

## 3. Explicit spacings and Poisson clocks

For constant gaps the defects vanish, giving \(-\zeta(1/2)\). For mean-one exponential gaps the block law is gamma of shape \(\ell\), and
\[
 F(t)=\sum_{\ell\ge1}\frac{\Gamma(\ell+1/2)}{\Gamma(\ell+1)}\,e^{-t\ell}
       =\sqrt\pi\left((1-e^{-t})^{-1/2}-1\right).
\]
Thus (6) has \(\gamma_L=\sqrt\pi\), yielding the stated Poisson-clock coefficient. More generally, mean-one gamma gaps of shape \(a>0\) have \(w_\ell=\Gamma(a\ell+1/2)/(\sqrt a\,\ell\,\Gamma(a\ell))\), giving an explicit convergent constant for the entire Dirichlet spacing family.

Conditional on having \(N\) Poisson observations, the times are \(N\) iid uniform order statistics. With both endpoints included their gaps are normalized exponentials. With the last endpoint omitted, the final observed time \(U_N\) has beta law \(\operatorname{Beta}(N,1)\); conditional on it, the previous rescaled uniform times are independent of \(U_N\), and the \(N\) gaps up to \(U_N\) are normalized exponentials after dividing by \(U_N\). Scaling gives an extra factor \(\mathbb E U_N^{d/2}=N/(N+d/2)\) in the mean, tending to one at positive or infinite critical ratio; the empty case is immaterial. At zero critical ratio the endpoint-included comparison bounds the same quantity. Since \(N/d^3\) tends in probability to the same limiting ratio as its Poisson mean, the deterministic-step conclusions apply conditionally along subsequences; the volume ratios bounded by one allow averaging. This proves the Poisson assertion, sharpening Eldan's order bounds.
