# Terminal heat variation and a single-scale near-harmonic criterion for uniform doubling

**Status.** An equivalence, not a proof of the missing estimate. Forward changes in the **starting** point of the heat law are controlled by the [quadratic power Harnack companion](doubling-quadratic-power.md). The issue below is variation in the **terminal** point, integrated under a single starting law. Reversibility alone does not exchange these two pointwise assertions.

Use connected simple graphs on at least two vertices, degrees \(1\le m(x)\le D\), nonnegative half-lazy Ollivier curvature, \(P\) the simple walk, \(L=P-I\), \(P_t=e^{tL}\), \(V_x(r)=m(B(x,r))\). Let \(p_t(x,z)=P_t(x,z)/m(z)\) denote the symmetric **density**, not the transition probability. For a strictly positive density h with \(\sum m h=1\), put
\[
  J_b(h)=\sum_x m(x)h(x)\sum_y P(x,y)
          \left|\frac{h(y)}{h(x)}-1\right|^b
       \qquad(b\ge1).
\]
In particular \(J_1\) is twice the sum of absolute differences over unoriented edges. We use \(\Gamma g(x)=\tfrac12\sum_yP(x,y)|g(y)-g(x)|^2\).

### The test family

Let \(w_2(s)=60s^2(1-s)^3,\ w_3(s)=140s^3(1-s)^3\) be probability densities on \([0,1]\). Define
\[
 R_j(T)=\int_0^1 w_j(s)P_{sT}\,ds,\qquad
 \sigma_T=K\log(T)/\sqrt T,\qquad
 \phi_{o,T}(x)=Z_{o,T}^{-1}\exp(-\sigma_T d(o,x)),\qquad
 H_{o,T}=R_3(T)\phi_{o,T}
\]
for \(T\ge2\), normalizing \(\phi\) in \(\ell^1(m)\). Take \(K=2D+6\). The normalization is finite by [Ding–Liu–Zhou, Theorem 2.1](https://arxiv.org/pdf/2612.15157#page=2), which gives \(|B(x,r)|\le(1+r)^{2D-2}\) for \(D\ge2\) (the two-point case is immediate).

**Theorem.** On any class with this fixed D the following are equivalent with uniform finite constants. The lower threshold \(T_0\ge2\) can be any sufficiently large constant depending only on D.

1. \(V_o(2R)\le C V_o(R)\) for all roots and real \(R\ge1\).
2. \(J_6(p_t(o,\cdot))\le C t^{-3}\) for all roots and \(t\ge1\).
3. \(J_6(H_{o,T})\le C T^{-3}\) for all roots and \(T\ge T_0\).
4. \(J_1(H_{o,T})\le C T^{-1/2}\) for all roots and \(T\ge T_0\).

Also \(J_1(p_t(o,\cdot))\le C t^{-1/2}\) for all \(t\ge1\) is equivalent to these assertions. In (3) one can replace \(J_6(H)\) by \(\sum_x m(x)H(x)\Gamma(\log H)(x)^3\).

**Unconditional regularity.** Without assuming any of (1)–(4), the test family satisfies
\[
 \begin{split}
  &\sum_x m(x)\phi_{o,T}(x)d(o,x)\le C_D\sqrt T,\\
  &\sum_x m(x) H_{o,T}(x)
        \left|\frac{L H_{o,T}(x)}{H_{o,T}(x)}\right|^3
                      \le C T^{-3},\\
  &\sup_{0\le t\le T}\operatorname{Lip}(\log P_t\phi_{o,T})
      +\operatorname{Lip}(\log H_{o,T})
                     \le C_D (\log T)^{2B_D}/\sqrt T
 \end{split}                                                        \tag{5}
\]
for all \(T\ge T_0\), with a finite exponent \(B_D\) specified in §4. In particular the last bound tends to zero.

This isolates the missing estimate. A bound by a fixed multiple of the second line of (5) for the integrated cube of \(\Gamma(\log H)\), even just on these H, would suffice. This is inspired by [Ding–Liu–Zhou, Proposition 4.2](https://arxiv.org/pdf/2611.02010#page=14), **not** an application under their hypotheses: their estimate assumes Bakry–Émery curvature. In their Appendix 8, the sign of the weighted Bochner form and its positive-semidefinite polarization against a vertex indicator are separate uses of that curvature, beyond small log increments. Here the heat is the ordinary linear semigroup throughout. No such Bochner inequality is asserted under Ollivier curvature.

## 1. Averaging and the forward implication from variation

The first line of (5) follows by summing beyond \(\sqrt T\) using \(Z_{o,T}\ge1\). Indeed, with \(N=2D-2\) and \(T\) large,
\[
 \sum_{n>\sqrt T} D n(1+n)^N e^{-\sigma_T n}
 \le C_D T^{-K/2}\sigma_T^{-(N+2)}\le C_D.
\]
The part inside contributes at most \(\sqrt T\). For the second line use
\[
 L H=-T^{-1}\int_0^1 w_3'(s)P_{sT}\phi\,ds.
\]
This is integration by parts with a bounded generator on \(\ell^1(m)\). At each x divide by \(H(x)\) and use Jensen with the probability density \(w_3(s)P_{sT}\phi(x)/H(x)\). Summing gives the explicit constant \(\int_0^1 |w_3'|^3/w_3^2\,ds<\infty\), since the powers at both ends are exactly integrable.

To prove (4) implies (1), let f be any bounded real 1-Lipschitz function. Write \(u_T=L R_3(T) f\). Then
\[
 \operatorname{Lip}(u_T)\le \frac{\|w_3'\|_1}{T},\qquad
 \frac{d}{dT}R_2(T)f=\tfrac37 u_T.
\]
The first identity used for the bound is the same integration by parts, now on bounded functions, together with \(\operatorname{Lip}(P_s f)\le1\). This contraction follows by Poissonizing the half-lazy kernel. The derivative follows from \(s w_2=(3/7)w_3\); **the derivative is not taken on a moving initial density**.

By reversibility and absolute summability,
\[
 \big|\langle\phi_{o,T},u_T\rangle_m\big|
      =\big|\langle H_{o,T},Lf\rangle_m\big|
      \le\tfrac12 J_1(H_{o,T}).
\]
By the first line of (5) and the Lipschitz estimate on \(u_T\), replacing the \(\phi\)-average by \(u_T(o)\) costs at most \(C_D/\sqrt T\). Under (4) it follows that \(|\frac{d}{dT}R_2(T)f(o)|\le C/\sqrt T\) for \(T\ge T_0\). Integrate from \(T_0\), using \(|R_2(T_0)f(o)-f(o)|\le T_0\) by the expected jump count. Apply this to \(f=\min(d(o,\cdot),n)\) and let \(n\to\infty\). Then
\[
    \int_0^1 w_2(s)P_{sT}d(o,\cdot)(o)\,ds\le C\sqrt T.
\]
The weight of \([1/3,2/3]\) is a positive constant. Thus some \(t\in[T/3,2T/3]\) satisfies \(P_t d(o,\cdot)(o)\le C_1\sqrt T\), uniformly. For \(R\ge2C_1\sqrt{T_0}\) set \(T=(R/(2C_1))^2\). Then \(P_t\mathbf1_{B(o,R)}(o)\ge1/2\) by Markov. By the companion's same-time quadratic power Harnack inequality at exponent two,
\[
       P_t\mathbf1_{B(o,R)}(y)
        \ge \tfrac14\exp(-4A_D R^2/t)\ge c_D'>0
                \quad(y\in B(o,2R)).
\]
Here and below constants in implications may also depend on the input bound. Integrate over \(B(o,2R)\) against m and use invariance of m to obtain (1); bounded radii are covered by the degree bound. This is the elementary averaging-to-doubling argument; compare [Zhou, Theorem 2.5](https://arxiv.org/pdf/2607.27162#page=5) for the displacement criterion.

## 2. The reverse implication uses doubling and heat-law estimates

Assume (1). For \(t\ge1\), take \(V=V_o(\sqrt t)\). Iterating doubling, \(V_o((k+1)\sqrt t)\le C(k+1)^N V\) for integers \(k\ge0\), with a possibly new exponent N. For any fixed \(a>1\), integrate the power Harnack inequality starting at o and comparing to points of \(B(o,\sqrt t)\). Invariance gives
\[
             |P_t f(o)|^a\le C_a V^{-1}\|f\|_{\ell^a(m)}^a.
\]
Thus \(\|p_t(o,\cdot)\|_q\le C_q V^{-1+1/q}\) for \(1<q<\infty\), by duality. We will also use a tail estimate, proved next rather than inferring one from doubling alone.

For \(A_k=\{z:k\sqrt t\le d(o,z)<(k+1)\sqrt t\}\) and \(B=B(o,\sqrt t)\), the exponent-two version **before** the last integration bound gives
\[
          P_t\mathbf1_{A_k}(o)^2
               \le C V^{-1}\langle\mathbf1_B,P_t\mathbf1_{A_k}\rangle_m.
\]
For sets U,W of finite mass and distance d, the right kind of off-diagonal estimate is
\[
 |\langle\mathbf1_U,P_t\mathbf1_W\rangle_m|
       \le \sqrt{m(U)m(W)}\,\mathbb P(|S_{N_t}|\ge d)
       \le 2e\,\sqrt{m(U)m(W)}\,e^{-d/\sqrt t}.
\]
Indeed for the simple symmetric walk S on the integers and independent \(N_t\sim\mathrm{Pois}(t)\), expand \(P^j\) as the average of the Chebyshev polynomials \(T_{|S_j|}(P)\) via \(\cos^j u=\mathbb E\cos(S_j u)\). Each polynomial has operator norm at most one on \(\ell^2(m)\) by self-adjointness and vanishes between the sets when its degree is less than d. Poissonize and apply exponential Markov with parameter \(1/\sqrt t\), using \(t(\cosh(1/\sqrt t)-1)\le1\). It follows, absorbing the polynomial from doubling, that
\[
                P_t\mathbf1_{A_k}(o)\le C e^{-c k}.                 \tag{6}
\]
In particular
\[
 \sum_z m(z)\sqrt{p_t(o,z)}\le C\sqrt V,\qquad
 \|\mathbf1_{\{d(o,\cdot)\ge R\}}p_t(o,\cdot)\|_2
           \le C e^{-cR/\sqrt t}V^{-1/2}.                            \tag{7}
\]
The first follows by annular Cauchy–Schwarz and (6). For the second interpolate the restricted \(L^1\) estimate from (6) with the \(L^4\) estimate above using weights \(1/3,2/3\).

For \(t\ge2\), write \(p_t(o,z)\) as the \(\ell^2(m)\) inner product of the time-\(t/2\) densities from o and z. Each summand has its index at distance at least \(d(o,z)/2\) from one of those roots. Hence (7) and doubling give
\[
 p_t(o,z)\le C e^{-c d(o,z)/\sqrt t}
                (V_o(\sqrt t)V_z(\sqrt t))^{-1/2}
            \le C/V_o(\sqrt t).
\]
In the last step \(V_o(\sqrt t)\le C(1+d(o,z)/\sqrt t)^N V_z(\sqrt t)\) by inclusion and doubling.

Now take \(t\ge4\), \(f=p_{t/2}(o,\cdot)\), \(h=p_t(o,\cdot)=P_{t/2}f\). The companion's **starting-point** gradient estimate with \(a=12/11\) gives on each edge \(x\sim y\)
\[
 |h(y)-h(x)|\le C t^{-1/2}(P_{t/2} f^a(x))^{1/a}
       \le C t^{-1/2} V^{-1/12} h(x)^{11/12},
\]
using the last supremum bound on f. Consequently
\[
 J_6(h)\le C t^{-3} V^{-1/2}\sum_x m(x)\sqrt{h(x)}
           \le C t^{-3}.
\]
For \(1\le t\le4\) append the jump \(y\to x\) to walks from o ending at y. If X is the P-chain from o, the Poisson series and reversibility give
\[
 \frac{p_t(o,y)}{p_t(o,x)}
       \le\frac{\mathbb E[N_t\mid X_{N_t}=x]}{tP(x,y)} .
\]
Indeed \(\mathbb E[N_t\mathbf1_{\{X_{N_t}=x\}}]\ge tP(y,x)P_t(o,y)\). Conditional Jensen bounds \(J_6\) on this compact time range by \(C_D(1+\mathbb E N_t^6)\), finishing (2).

## 3. Mixtures and small time

For a probability mixture \(h=\int h_i\,d\nu(i)\) of positive densities, \(J_b(h)\le\int J_b(h_i)\,d\nu(i)\): at each x use Jensen under the weights \(h_i(x)d\nu(i)/h(x)\). Reversibility represents \(P_t\phi_{o,T}\) as a mixture of terminal densities from starting points chosen according to \(\phi_{o,T}m\). Thus (2) gives \(J_6(P_t\phi_{o,T})\le C t^{-3}\) for \(t\ge1\). For \(0\le t\le1\), since \(\sigma_T\le1\) for sufficiently large T,
\[
         e^{-\sigma_T t}
            \le (P_t\phi)(x)/\phi(x)
            \le \exp(t(e^{\sigma_T}-1))
\]
by the jump count and Jensen. Therefore the neighboring ratios are bounded and \(J_6\le C\) there. Applying the mixture bound to \(H\) proves
\[
 J_6(H)\le C\int_0^1 w_3(s)\min(1,(sT)^{-3})\,ds
             \le C T^{-3}\int_0^1 140(1-s)^3\,ds .
\]
The region \(s<1/T\) in fact contributes \(O(T^{-4})\). This proves (2) implies (3); (3) implies (4) by Hölder. The version with \(J_1(p_t)\) follows either by the same mixture proof at power one or by direct integration against bounded 1-Lipschitz tests.

## 4. Quantified edge score growth and the last line of (5)

This step does **not** use doubling. We spell out the exponent dependence, since a fixed-exponent statement alone does not justify taking exponents growing with T.

Let \(\mu_t=P_t(x,\cdot)\) be the heat **probability** from x and \(g_t=P_t(y,\cdot)/\mu_t-1\) for an edge \(x\sim y\). Use \(A_D\ge1\) in the companion's quadratic power Harnack inequality at exponent two and \(C_2\) in \(\|g_t\|_{L^2(\mu_t)}\le C_2/\sqrt t\). Define
\[
   L_*=1+6400 A_D,\quad M=20^{1/4},\quad
   G=3/2,\qquad B_D=\log_G(M\sqrt{L_*}).
\]
For \(r\ge2,\ j=\lceil\log_G(r/2)\rceil,\ r_i=2G^i\), we claim
\[
       \|g_t\|_{L^r(\mu_t)}
          \le C_D r^{B_D}/\sqrt t
           \qquad\text{if } t\ge r_j L_*^j .                         \tag{8}
\]
To see this, repeat the truncated argument of the companion with its now-established exponent-two estimate. At times \(s\ge1,\ t=L_*s\), put \(D_s=B(x,8s)\). The map
\[
      f\longmapsto \mathbf1_{D_s}P_{t-s} f:
             L^2(\mu_t)\longrightarrow L^4(\mu_s)
\]
has norm at most M. In fact for input norm one, the set \(E=\{P_{t-s}|f|^2\le2\}\) has \(\mu_s\)-mass at least \(1/2\); the fourth power of the output on \(D_s\) is at most \(4\exp(2A_D d(\cdot,E)^2/(t-s))\). Its integral is at most 20 by the companion's (5). Interpolation with \(L^1\) contraction and duality as there give the dual gain \(r_{i-1}\to r_i\) with norm at most M. For the complementary part use ordinary conditional-expectation contraction at the **new** exponent, and the companion's Poisson tail (9). In full,
\[
  \|g_{L_*s}\|_{L^{r_i}(\mu_{L_*s})}
    \le M\|g_s\|_{L^{r_{i-1}}(\mu_s)}
         +2\exp\!\left(\frac{8 r_i}{\kappa s}-\frac{c s}{r_i}\right),
  \qquad \kappa=1/D,\quad c=2-4(e^{3/8}-1)>0 .
\]
For \(s\ge r_i\) the last term is at most \(C_*\sqrt{r_i/s}\), \(C_*=2e^{8/\kappa}/\sqrt{2ec}\). Iterate from time \(t/L_*^j\) to t. The threshold in (8) guarantees \(s\ge r_i\) at every step. Multiplication by the square root of the current time bounds the result by
\[
 (M\sqrt{L_*})^j
 \left(C_2+C_*\sqrt{2L_*}
        \sum_{i=1}^j\left(\frac{\sqrt G}{M\sqrt{L_*}}\right)^i\right).
\]
The series is bounded independently of j, and \(r\le r_j\le G r\); monotonicity in the exponent proves (8).

For any bounded 1-Lipschitz F and \(0\le a\le1\),
\[
        P_t e^{aF}(x)
           \le \exp\!\left(a P_t F(x)+\tfrac e2 a^2t\right).           \tag{9}
\]
Indeed differentiate \(P_s\exp(aP_{t-s}F)(x)\) for \(0\le s\le t\). Its derivative is at most \(ea^2/2\) times itself, because the heat stays 1-Lipschitz and \(e^v-1-v\le ev^2/2\) for \(|v|\le1\). Integrate and pass to \(F=-d(o,\cdot)\) by truncation, justified by the jump-count first moment. Put \(\phi=\phi_{o,T},\ \sigma=\sigma_T\), take \(T\) large enough for \(2\sigma\le1\), and use Jensen on the denominator to get
\[
       \|\phi\|_{L^2(\mu_t)}/P_t\phi(x)\le e^{e\sigma^2 t}.
\]
For \(0<t\le \sigma^{-2}\), the **variance** version of reverse Poincaré in the companion bounds
\[
   \left|\frac{P_t\phi(y)}{P_t\phi(x)}-1\right|
     \le C_D t^{-1/2}\sqrt{e^{2e\sigma^2t}-1}
     \le C_D\sigma .
\]
At time zero the direct bound is \(e^\sigma-1\). For \(\sigma^{-2}\le t\le T\), set \(r=2e\sigma^2 t\ge2\). The threshold in (8) holds simultaneously throughout this interval for large T: indeed
\[
 r_j L_*^j
   \le G L_* r(r/2)^{\log_G L_*}
   \le C_D(1+\log T)^{2(1+\log_G L_*)},
 \qquad t\ge T/(K^2\log^2 T).
\]
Interpolation between \(L^1\) and \(L^2\) with weight \(2/r\) on the latter gives
\[
  \|\phi\|_{L^{r/(r-1)}(\mu_t)}/P_t\phi(x)
                   \le e^{2e\sigma^2t/r}=e.
\]
Apply Hölder to \(g_t\phi\), using (8), to bound the relative edge difference by
\[
  C_D r^{B_D}/\sqrt t
       \le C_D (\log T)^{2B_D}/\sqrt T
\]
since \(B_D\ge1/2\). These bounds tend uniformly to zero, and thus also control log increments up to a fixed factor. Integrating the resulting two-sided neighbor comparisons against the positive beta density gives the same log-Lipschitz control for H. This proves (5).

Finally, when the log increments are bounded by one, \(|H(y)/H(x)-1|\) is comparable to \(|\log H(y)-\log H(x)|\). The third power of the average of squared increments and the average of sixth powers are comparable with constants depending on D, by Jensen and the lower atom bound. This proves the stated alternative form of (3).

**Remaining issue.** The last line of (5) gives a polylogarithmic loss if substituted directly into \(J_1\) or \(J_6\). A uniform, loss-free integrated estimate is still required.