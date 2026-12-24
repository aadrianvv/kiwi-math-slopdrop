# Quadratic power Harnack for every exponent, and reverse Poincaré

Use the same hypotheses as the initial power-Harnack and terminal-gradient companions: \(P\) is an irreducible discrete-time Markov kernel with symmetric off-diagonal support on a finite or countable set, graph distance \(d\), \(\kappa=\inf_{x\sim y}P(x,y)>0\), and the half-lazy kernel is nonexpanding in \(W_1\). Write \(P_t=\exp(t(P-I))\). Exclude the trivial singleton. No reversibility or invariant measure is required.

**Theorem.** For every \(a>1\) there is \(C_{\kappa,a}<\infty\) such that for \(x,y\), \(t>0\), and nonnegative \(f\),
\[
               (P_t f(y))^a\ \le\
       \exp\!\left(C_{\kappa,a}\frac{d(x,y)^2}{t}\right)P_t(f^a)(x).       \tag{1}
\]
For every edge \(x\sim y\), \(t\ge1\), and every \(a>1\),
\[
 |P_t f(y)-P_t f(x)|\le
 \frac{C_{\kappa,a}}{\sqrt t}\,(P_t|f|^a(x))^{1/a}.                       \tag{2}
\]
For \(a=2\) this holds for **all** \(t>0\); subtracting a constant gives the pointwise reverse Poincaré estimate
\[
 |P_t f(y)-P_t f(x)|^2\le
 \frac{C_{\kappa}}t\big(P_t |f|^2(x)-|P_t f(x)|^2\big).                    \tag{3}
\]
In particular (1) for \(a=2\) gives a log-Harnack estimate with strictly quadratic cost by applying it to \(f^{1/2}\) and using Jensen. These are heat laws at the same time; they do not by themselves settle uniform volume doubling.

The main step is a **truncated** gain of integrability between two successive heat laws from one root. An untruncated gain with these changing measures is in general false, even on the line.

Fix \(x\) and abbreviate \(\mu_t=P_t(x,\cdot)\); each law has full support for \(t>0\). For a second root \(y\) put
\[
 b_t^y(z)=P_t(y,z)/\mu_t(z),\qquad g_t^y=b_t^y-1,\qquad d_0=d(x,y).
\]
From the two companions, with \(p=1+1600/\kappa\), \(q=p/(p-1)\), we have
\[
  (P_t f(y))^p\le e^{(p-1)(d_0/\sqrt t+d_0^2/t)}P_t(f^p)(x),\quad
 \|g_t^y\|_{L^q(\mu_t)}\le C_\kappa/\sqrt t\quad(d_0=1).                 \tag{4}
\]
By duality the first bound gives \(\|b_t^y\|_{L^q(\mu_t)}\le\exp((d_0/\sqrt t+d_0^2/t)/q)\) for all pairs. We will upgrade both moment bounds.

## 1. Concentration up to a fixed linear radius

Use \(K=(3I+P)/4\), a \(W_1\)-contraction by convexity and shortest paths, and a \(K\)-walk \(X\) from \(x\). Its endpoint at an independent time \(N\sim\mathrm{Pois}(4s)\) has law \(\mu_s\). For \(s\ge1\), put \(D_s=\{z:d(x,z)\le8s\}\).

If \(\mu_s(B)\ge1/2\), write \(l(z)=d(z,B)\). Then
\[
       \int_{D_s}\exp(l(z)^2/(3200s))\,d\mu_s(z)\le5 .                       \tag{5}
\]
Indeed \(B\) meets \(D_s\), since \(\mathbb P(N>8s)<1/2\) by Markov's inequality (the event uses a strict threshold). Thus \(l\le16s\) on \(D_s\). Write \(m=\lfloor4s\rfloor\) and \(M=\mathbb E l(X_m)\). The martingale \(K^{m-i}l(X_i)\), \(0\le i\le m\), has jumps at most two in absolute value by contraction and the unit step bound. Hence its variance at time \(m\) is at most \(4m\); also \(|l(X_N)-l(X_m)|\le|N-m|\) on the same path. Consequently
\[
  \mathbb E(l(X_N)-M)^2\le 2(4m+4s+1)\le42s,\qquad M\le10\sqrt s
\]
by the mass at \(l=0\). For \(20\sqrt s\le r\le16s\),
\[
 \mathbb P(l(X_N)>r)\le
 \mathbb P(l(X_m)-M>r/4)+\mathbb P(|N-m|>r/4)
                 \le4e^{-r^2/(1600s)}.
\]
For the first term use Azuma with variance proxy \(4m\); for the second, \(r\ge20\) gives \(|N-4s|>r/8\), and the Poisson tail at deviation \(u\) is at most \(2\exp(-u^2/(2(4s+u)))\). For smaller \(r\) the displayed upper bound is at least one. Integrating this tail on \(D_s\) gives (5): the expectation is bounded by \(1+\int_0^\infty 4e^{-v}dv\), using the variable \(v=l^2/(3200s)\).

## 2. A truncated gain for the dual transition

Set \(L=1+12800(p-1)\), \(t=Ls\), \(s\ge1\). Let \(T_{s,t}=P_{t-s}\), acting **from** functions on \((V,\mu_t)\) **to** functions on \((V,\mu_s)\). The positive operator
\[
                          S_{s,t}=\mathbf1_{D_s}T_{s,t}
\]
is contractive \(L^1(\mu_t)\to L^1(\mu_s)\) by \(\mu_sP_{t-s}=\mu_t\). It also satisfies
\[
      \|S_{s,t}\|_{L^p(\mu_t)\to L^{2p}(\mu_s)}
                      \le M_0=(20e^{2(p-1)})^{1/(2p)}.                    \tag{6}
\]
Normalize \(\|f\|_{L^p(\mu_t)}=1\), and take
\(B=\{z:P_{t-s}|f|^p(z)\le2\}\); it has \(\mu_s\) mass at least \(1/2\). Apply (4) to \(|f|\) at \(z\) and a nearest point of \(B\). Then
\[
 |P_{t-s} f(z)|^{2p}\le
 4\exp\!\left(2(p-1)\left[\frac{l(z)}{\sqrt{t-s}}+
                                \frac{l(z)^2}{t-s}\right]\right)
 \le 4 e^{2(p-1)}\exp(l(z)^2/(3200s)),
\]
since \(v+v^2\le 1+2v^2\). Integrating on \(D_s\) proves (6).

Write \(T_{s,t}^*\) for the dual map with respect to **these two probability laws**:
\[
 (T_{s,t}^*h)(z)=\frac{\sum_v\mu_s(v)P_{t-s}(v,z)h(v)}{\mu_t(z)}.
\]
It is a conditional expectation, contractive at every fixed exponent; \(S_{s,t}^*h=T_{s,t}^*(\mathbf1_{D_s}h)\). Interpolating the two bounds for \(S_{s,t}\) gives, for
\[
                  G=\frac{2p-1}{2(p-1)}>1,\qquad r\ge q,
\]
the estimate
\[
   \|T_{s,t}^*(\mathbf1_{D_s}h)\|_{L^{Gr}(\mu_t)}
                        \le M_0\|h\|_{L^r(\mu_s)}.                        \tag{7}
\]
Indeed the primal interpolated exponents \(a,b\) satisfy
\(1/a=1-\theta+\theta/p,\ 1/b=1-\theta+\theta/(2p)\), and hence \(a'=Gb'\), with \(b'\) ranging from \(2p/(2p-1)\) to infinity. One can use the usual interpolation theorem or directly split a nonnegative \(f\) as \((f^a)^{1-\theta}(f^{a/p})^\theta\) and apply Hölder first in the transition and then in \(\mu_s\).

## 3. Poisson tails suffice even for a distant starting point

For any \(s>0\), a prescribed path of \(d_0\) steps from \(x\) to \(y\) has \(K\)-probability at least \((\kappa/4)^{d_0}\). Prepending this path to each term of the Poisson expansion from \(y\) gives
\[
 b_s^y(z)
 \le\mathbb E_x\!\left[\left.
  \frac{(N)_{d_0}}{(\kappa s)^{d_0}}\right|X_N=z\right],
 \qquad (m)_k=m(m-1)\cdots(m-k+1),
 \tag{8}
\]
with zero falling factorial for \(m<k\). Indeed the ratio of the mass at \(m-d_0\) to that at \(m\) is \((m)_{d_0}/(4s)^{d_0}\).

For any finite \(v\ge1\), by conditional Jensen, for \(s\ge1\)
\[
 \int_{D_s^c}(b_s^y)^v\,d\mu_s
 \le\mathbb E\big[(N/(\kappa s))^{v d_0}\mathbf1_{\{N>8s\}}\big]
 \le \exp\!\left(8v^2d_0^2/(\kappa s)-c s\right),                       \tag{9}
\]
where \(c=2-4(e^{3/8}-1)>0\). For \(d_0=0\) take the power as one. To check (9), use \(\log_+(u)\le2\sqrt u\) and
\[
 2v d_0\sqrt{N/(\kappa s)}\le N/8+8v^2d_0^2/(\kappa s),\qquad
 \mathbb E[e^{N/8}\mathbf1_{\{N>8s\}}]\le e^{-2s}\mathbb E e^{3N/8}.
\]
Without truncation this also proves for \(s>0\)
\[
             \int(b_s^y)^v\,d\mu_s
       \le \exp\!\left(8v^2 d_0^2/(\kappa s)+4s(e^{1/8}-1)\right).        \tag{10}
\]
In particular when \(d_0=1\), both the \(v\)-norm of the tail of \(g_s^y\) and that of \(b_s^y\) are \(O_{\kappa,v}(e^{-c s/v})\) for \(s\ge1\). For \(0<s<1\) the second moment in (8) for \(d_0=1\) gives \(\|g_s^y\|_2\le1+\sqrt{4s+16s^2}/(\kappa s)=O_\kappa(s^{-1/2})\).

## 4. Iteration with a fresh truncation at each step

For each fixed \(y\) the exact identities
\[
       T_{s,t}^* b_s^y=b_t^y,\qquad T_{s,t}^* g_s^y=g_t^y
\]
follow from the semigroup law. Thus for either \(h=b^y\) or \(h=g^y\),
\[
 \|h_{Ls}\|_{L^{Gr}(\mu_{Ls})}
 \le M_0\|h_s\|_{L^r(\mu_s)}
         +\|\mathbf1_{D_s^c}h_s\|_{L^{Gr}(\mu_s)},                        \tag{11}
\]
using (7) on the inside and ordinary \(Gr\)-contractivity outside. In particular the tail term is evaluated at the **new, larger exponent**, but only for an actual likelihood ratio or centered likelihood ratio, which is exactly what (9) controls.

By induction for every \(r=qG^j\), \(j\ge0\), and all \(t\ge1\),
\[
 \begin{split}
  \|b_t^y\|_{L^r(\mu_t)}
      &\le C_{\kappa,r}\exp(C_{\kappa,r}d_0^2/t),\\
  \|g_t^y\|_{L^r(\mu_t)}
      &\le C_{\kappa,r}/\sqrt t\qquad(d_0=1).
 \end{split}                                                          \tag{12}
\]
The base is (4), absorbing \(v+v^2\le1+2v^2\). In the step to \(Gr\), for \(t\ge L\) use (11) with \(s=t/L\); (9) bounds the new tail by \(e^{8Gr d_0^2/(\kappa s)}\) in the first line and by \(O_{\kappa,r}(s^{-1/2})\) in the second. The first-line exponent constant grows by at most a fixed multiple depending on \(L,\kappa,r\), and the second-line prefactor by at most a fixed multiple of \(\sqrt L\), at that step. For \(1\le t<L\) the new bounds follow directly from (10), including the factor \(t^{-1/2}\ge L^{-1/2}\) in the edge case. Thus all constants are finite and independent of \(t,x,y\); there is no claim of favorable dependence on the chosen exponent. Monotonicity of probability-space norms extends (12) to every fixed finite \(r\ge1\). Duality now proves (2), and §3 gives the short-time extension (3).

## 5. Pure quadratic cost

Let \(m\ge2\) be any fixed finite exponent. For \(1\le d_0\le\sqrt t\), choose a shortest path from \(x\) to \(y\). For each consecutive pair \(u,w\) on it, write \(\nu_u=P_t(u,\cdot)\) and \(\nu_w=P_t(w,\cdot)\). By (12) at the edge with root \(u\), and then at the pair \(x,u\),
\[
 \begin{aligned}
 \|(\nu_w-\nu_u)/\mu_t\|_{L^m(\mu_t)}
 &\le\|\nu_w/\nu_u-1\|_{L^{2m}(\nu_u)}
        \ \|\nu_u/\mu_t\|_{L^{2m-1}(\mu_t)}^{(2m-1)/(2m)}\\
 &\le C_{\kappa,m}/\sqrt t .
 \end{aligned}
\]
Indeed the \(m\)-th power integrates \(|\nu_w/\nu_u-1|^m(\nu_u/\mu_t)^{m-1}\) against \(\nu_u\), and Cauchy–Schwarz gives the first line. Summing along the path proves \(\|g_t^y\|_m\le C_{\kappa,m} d_0/\sqrt t\). The inequality
\[
                  z^m\le1+m(z-1)+C_m\big((z-1)^2+|z-1|^m\big),
                  \qquad z\ge0 ,
\]
follows from Taylor's theorem on \([0,2]\) and a direct comparison for \(z>2\). Since \(\int g_t^y\,d\mu_t=0\), we obtain
\[
            \int(b_t^y)^m\,d\mu_t\le1+C_{\kappa,m}d_0^2/t
                     \le\exp(C_{\kappa,m}d_0^2/t).
\]
When \(d_0>\sqrt t\) and \(t\ge1\), (12) already gives the exponential bound after absorbing a constant. For \(0<t<1\) and \(d_0\ge1\), (10) suffices. Equal starting points are automatic. Thus for any \(a>1\) take \(m\ge\max(2,a/(a-1))\) and apply Hölder and monotonicity of norms to get (1).

The use of changing marginal measures in this proof matters. On the continuous-time simple walk on \(\mathbb Z\), for fixed \(0<s<t\) and \(1<p<q\), a global gain \(P_{t-s}:L^p(\mu_t)\to L^q(\mu_s)\) cannot hold. Take \(f_R=\mathbf1_{\{R\}}/\mu_t(R)^{1/p}\). At \(R\) a positive holding probability gives output norm at least \(c_{t,s}\mu_s(R)^{1/q}\mu_t(R)^{-1/p}\). For either fixed time \(u\), \(\log\mu_u(R)=-R\log R+O_u(R)\) by the all-right exact-\(R\)-step lower bound and a Poisson jump-count upper bound. The last norm therefore diverges. The localized estimate (7) and the specific Poisson control of actual likelihood ratios in (11) avoid this obstruction.

## 6. Comparison with earlier estimates

* The terminology “reverse Poincaré” is not uniform. [Münch, Theorem 2.5.1](https://arxiv.org/pdf/1907.13514#page=12) proves a global supremum-norm gradient bound for bounded input on reversible graphs, equivalently a total-variation bound. In (3) the right side instead involves the variance under the **single** heat law starting at the specified endpoint \(x\).
* [Zhou, Theorem 5.1](https://arxiv.org/pdf/2607.27162#page=15) works with the same symmetric-support, lower-jump and half-lazy contraction hypotheses. The stated relative entropy cost is \(32\kappa^{-1}(d^2/t+d/\sqrt t)\). In (1) the linear term is absent, including at neighboring roots and large times, and the comparison controls every fixed finite Rényi order above one, not only relative entropy.
* [Bai–Cheng–Hua](https://arxiv.org/pdf/2612.13096#page=2) study harmonic functions for the normalized walk on infinite bounded-degree simple graphs with nonnegative Lin–Lu–Yau curvature. Their controlled-coupling and positive harmonic function estimates are related but are not (1) for arbitrary heat input. [Ding–Liu–Zhou, Theorem 1.2](https://arxiv.org/pdf/2611.02010#page=3) obtain a purely quadratic log-Harnack cost at \(K=0\) under **Bakry–Émery** \(\mathrm{CD}(K,\infty)\), with a reversible kernel and comparable reversible masses in their standing hypotheses. Their [Ollivier-curvature paper, Theorem 2.1](https://arxiv.org/pdf/2612.15157#page=2) instead proves absolute polynomial volume growth under the weak kernel hypotheses used here.

This comparison identifies the differences from these particular statements; it is not an exhaustive priority claim.