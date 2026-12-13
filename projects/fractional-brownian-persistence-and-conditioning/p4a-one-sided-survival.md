# A power-saving asymptotic for one-sided fractional Brownian survival

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r020.md)

> **Lean:** [Continuous level-one theorem](../../formalization/KiwiLean/P4a/OneSided.lean) · [Moving barriers and integer observations](../../formalization/KiwiLean/P4a/MovingSurvival.lean) · [Replay](../../formalization/replays/check-p4a.sh). The replay checks the original Gaussian path laws, the positive leading constants, and the relative power-saving errors for every Hurst index in the open interval.

Let $0<H<1$ and let $B_H$ be the centered Gaussian process on $[0,\infty)$ with continuous paths and covariance
$$
     \tfrac12(t^{2H}+s^{2H}-|t-s|^{2H}).
$$
For each such $H$ there exist $C_H,\delta_H>0$ with
$$
 \boxed{\displaystyle
 \Pr\{B_H(t)\le1,\ 0\le t\le T\}
   = C_H T^{-(1-H)}\left(1+O_H(T^{-\delta_H})\right).}             \tag{1}
$$
In particular this answers the order question in [Aurzada and Baumgarten, p. 2 after (1)](https://arxiv.org/pdf/1301.0424#page=2). For $H<1/2$ the equivalent without a remainder was obtained by [Mönch, Theorem B](https://arxiv.org/abs/2607.21374). The classical $H=1/2$ case follows from reflection. The constants in our proof are spectral and no uniformity at the endpoints is claimed.

The key is a compact Markov realization of the process in logarithmic time. In the case $H>1/2$ the exponential terms of its covariance have mixed signs. We construct two scalar filtered coordinates together with the fast modes. Keeping just two slow coordinates permits compactness.

## 1. The realization

The stationary process $Y(t)=e^{-Ht} B_H(e^t)$ has covariance at lag $t\ge0$
$$
 r(t)=\tfrac12 e^{-Ht}+\tfrac12 e^{Ht}(1-(1-e^{-t})^{2H})
     =\tfrac12 e^{-Ht}+H e^{-(1-H)t}
          +\sum_{j\ge2} c_j e^{-(j-H)t},
 \quad c_j=\frac{(-1)^{j+1}}2{2H\choose j}.
$$
The binomial series is absolutely convergent at zero as $|c_j|=O_H(j^{-1-2H})$, by the gamma ratio formula. Throughout, individual Ornstein–Uhlenbeck coordinates of rate $\lambda$ are stationary with variance one, driven by independent two-sided standard Brownian motions via $dV=-\lambda V\,dt+\sqrt{2\lambda}\,dW$.

If $H<1/2$, all the displayed coefficients are positive. Use one independent coordinate for each term and let $Y$ be their sum weighted by the square roots of these coefficients. The sum converges in mean square at each time. In particular there is a coordinate of rate $H$ with nonzero weight. If $H=1/2$ use a single coordinate of that rate.

If $H>1/2$, set $\lambda_j=j-H$, $d_j=-c_j>0$, and write $w_H=1/2$, $w_{1-H}=H$. Then
$$
 D:=\sum_{j\ge2}\lambda_j d_j=\sum_{a\in\{H,1-H\}} a w_a ,
$$
since $r'(0+)=0$ and the derivative series converges absolutely. Let
$$
 d_{aj}=d_j a w_a/D,\qquad b_{aj}=\sqrt{d_{aj}(\lambda_j^2-a^2)}.
$$
Use independent coordinates $V_{aj}$ of rate $\lambda_j$ for each $a,j$. Add two more coordinates
$$
 X_a(t)=\sum_{j\ge2} b_{aj}\int_{-\infty}^t e^{-a(t-s)}V_{aj}(s)\,ds,
             \qquad Y(t)=X_H(t)+X_{1-H}(t).                            \tag{2}
$$
For a single rate $\lambda>a$ the convolution in (2), before weighting, has covariance
$$
          \frac{(\lambda/a)e^{-a|t|}-e^{-\lambda|t|}}{\lambda^2-a^2}.
$$
Indeed its spectral density in the convention of Fourier transforms of covariances is $2\lambda/((\lambda^2+\xi^2)(a^2+\xi^2))$. The weighted variances sum to $\sum_j b_{aj}^2/[a(a+\lambda_j)]<\infty$ by the definition of $D$. Thus (2) is meant as a sum of the individual integrals in $L^2$. No pointwise sum of their forcing terms is needed. The covariance of $Y$ is exactly $r$. In every realization we use the continuous modification of $Y$, which exists by equality of the Gaussian finite-dimensional laws and the increment bound $\mathbf E|Y(t)-Y(s)|^2=O(|t-s|^{2H})$ for bounded lags.

Denote the full state by $Z(t)$ and its invariant law by $\mu$. It is a Markov process. In (2), for example,
$$
 X_a(t)=e^{-at}X_a(0)+\sum_j b_{aj}\int_0^t e^{-a(t-s)}V_{aj}(s)\,ds
$$
in mean square. Thus the future depends on the state at zero and independent innovations only. These identities suffice for all deterministic-time Markov assertions by using countable dense sets of output times. In stationarity the coordinates may be whitened to independent standard normals. Indeed in (2) subtract from $X_a$ its regression $\sum_j b_{aj}V_{aj}/(a+\lambda_j)$ at that time, then normalize. The residual variance is strictly positive because each convolution has positive conditional variance even given its own endpoint. The two families are independent. In particular a translation in the $X_H$ coordinate alone has an $L^2(\mu)$ density relative to $\mu$ for each fixed translation. The same assertion holds for translations of the rate-$H$ coordinate when $H\le1/2$.

## 2. Compact transitions

For every $t>0$ the joint law of $(Z(0),Z(t))$ has a strictly positive density in $L^2(\mu\otimes\mu)$. To see this, use the whitened coordinates and the cross-covariance matrix $A$ viewed as an operator on the index $\ell^2$. Its norm is at most one by Cauchy–Schwarz. On the ordinary Ornstein–Uhlenbeck coordinates the corresponding block is diagonal with entries $e^{-\lambda t}$, square summable. Only finitely many rows and columns are added for the filtered coordinates, so $A$ is Hilbert–Schmidt.

Its norm is strictly less than one. Otherwise, by compactness, a nonzero Gaussian linear functional of the terminal coordinates would be determined by the initial state. Undo whitening, so this functional is a square-summable linear combination of terminal ordinary coordinates plus scalar multiples of the terminal filtered coordinates if present. In each driving noise the two response functions at lag $u\in(0,t)$, apart from the common factor $\sqrt{2\lambda_j}$, are
$$
      e^{-\lambda_j u},\qquad
      b_{aj}\frac{e^{-au}-e^{-\lambda_j u}}{\lambda_j-a}.
$$
They are linearly independent. Zero innovation variance forces both coefficients to vanish, separately in each noise. With no filters only the first response is needed.

Now apply singular value decomposition. Orthogonal coordinate changes of a Gaussian sequence are understood as mean-square Gaussian sums, invertible modulo null sets. In these coordinates the law consists of independent pairs of standard normals with correlations $s_i$ the positive singular values, and any unpaired coordinates are independent. The finite products of density ratios relative to the independent law form a martingale with squared $L^2$ norms $\prod_i (1-s_i^2)^{-1}$ over the included pairs. These are bounded since $\sum s_i^2<\infty$ and $\sup s_i<1$. The limit density is positive almost surely: the event that the product tends to zero belongs to the tail sigma-field of independent pairs, and the limit has mean one. This proves the assertion.

## 3. Killing and strict positivity

Let $D_-=\{z:Y(z)<0\}$ using the state output. On $L^2(D_-,\mu)$ use the killed semigroup
$$
   K_t f(z)=\mathbf E_z[f(Z(t))\mathbf1_{\{Y(s)\le0,\ 0\le s\le t\}}].
$$
Values at fixed times on the boundary have zero stationary mass. By the deterministic-time Markov property these are a semigroup of contractions. They are strongly continuous at zero by continuity in probability of the individual state coordinates, continuity of $Y$, and approximation by bounded continuous cylinder functions. Their kernels are dominated by the free kernels and so are Hilbert–Schmidt.

The killed kernel is strictly positive almost everywhere on $D_-\times D_-$. We show this without any support assumption on an infinite-dimensional state bridge. Fix $t>0$ and a smooth function $g$ on $[0,t]$ negative in its interior, with $g,g'$ zero at the endpoints. There is a deterministic Cameron–Martin translation of one driving Brownian motion on this interval that adds $g$ to $Y$ and leaves **both full endpoint states unchanged**. For ordinary positive mixtures translate one ordinary coordinate by $g$ divided by its weight. To translate a coordinate of rate $\lambda$ by a smooth $v$ vanishing at zero, add drift $(v'+\lambda v)/\sqrt{2\lambda}$ to its noise. In (2) take just one $V_{aj}$ and set $v=(g'+ag)/b_{aj}$. Then $v$ vanishes at both ends and the corresponding convolution changes by exactly $g$.

Any stationary sample with both endpoint outputs negative has $Y+m g<0$ throughout the interval for some positive integer $m$, by continuity. If a positive-measure set of endpoint pairs received zero surviving mass, every such integer translation would still give it zero surviving mass by equivalence of translated noise laws. The union over $m$ contradicts the strictly positive free density of §2. This proves positivity.

## 4. The exponent and the prefactor

By the Jentzsch theorem for a compact integral operator with almost everywhere strictly positive kernel, $K_1$ has a strictly positive simple eigenvalue $q$ at its spectral radius, no other peripheral eigenvalue, and positive right and left eigenfunctions $f,g$ normalized by $\langle g,f\rangle=1$. Therefore, for some $\delta>0$,
$$
 q^{-m}K_1^m=f\langle g,\cdot\rangle+O(e^{-\delta m})
$$
in operator norm, by the spectral radius formula on the complementary invariant subspace. By commutation and strong continuity, $K_s f=q^s f$ for all $s\ge0$ (the scalar multiplier is positive, multiplicative and continuous). Applying $K_s$ for $0\le s<1$ gives the same estimate at real times, with $q=e^{-\theta}$.

To treat the actual barrier, impose the original survival event up to physical time one, equivalently $Y(s)\le e^{-Hs}$ for all $s\le0$. This event has positive probability since a continuous centered Gaussian process assigns positive mass to every ball around zero in the uniform norm on a compact interval, applied to $B_H$ on $[0,1]$. At log time zero translate just $X_H$ by $-1$ in (2), or the ordinary rate-$H$ coordinate by minus the reciprocal of its output weight for $H\le1/2$. Continue with the same innovations. The entire future output is changed by $-e^{-Hs}$, so the remaining condition is exactly survival below zero. This statement holds almost surely since the shifted starting law is absolutely continuous, and the deterministic response is valid at every rational time and hence by continuity.

The translated subprobability law at zero has density $h$ supported on $D_-$ and dominated by the density of the same shift of the unrestricted stationary law. Thus $h\in L^2(\mu)$ by §1 and $h\ge0$ is nonzero. Future innovations remain independent of this initial condition. Hence for $T\ge1$
$$
    \Pr\{B_H(t)\le1,\ 0\le t\le T\}
     =\langle h,K_{\log T}1\rangle
     =T^{-\theta}\left(\langle h,f\rangle\langle g,1\rangle+
                            O_H(T^{-\delta})\right).
$$
The leading product is finite and strictly positive. Finally the exponent theorem of [Molchan (1999)](https://doi.org/10.1007/s002200050669), or the two-sided logarithmic estimates of [Aurzada, Theorem 1](https://arxiv.org/pdf/1101.5072#page=2), gives $\theta=1-H$. This proves (1).

See the [extension to moving barriers and integer observations](supporting/fractional/moving.md) and [the scope and priority discussion](supporting/fractional/PRIOR.md).

## Prior work and what is new

* **Exponent and earlier bounds.** [Molchan (1999), Comm. Math. Phys. 205, 97–111](https://doi.org/10.1007/s002200050669) proved that the exponent is $1-H$, with $e^{\pm k\sqrt{\log T}}$ losses. [Aurzada (2011), Theorem 1](https://arxiv.org/pdf/1101.5072#page=2) reduced these to powers of $\log T$. [Aurzada, Guillotin-Plantard and Pène, Theorem 12, p. 13](https://arxiv.org/pdf/1606.00236#page=13) gave $cT^{-(1-H)}(\log T)^{-1/(2H)}\le p\le CT^{-(1-H)}$ for $1/2<H<1$. [Aurzada and Baumgarten (2013), p. 2](https://arxiv.org/pdf/1301.0424#page=2) record $p(T)\asymp T^{-(1-H)}$ as open.
* **The rough range.** [Mönch, arXiv:2607.21374v2, Theorem B, (2.21)–(2.22), p. 5](https://arxiv.org/pdf/2607.21374v2#page=5) (v1 23 July 2026) proves $p(T)=(C_H+o(1))T^{-(1-H)}$ for $0<H<1/2$, with an explicit formula for $C_H$. For $H<1/2$ the equivalent in (1) is therefore known; (1) adds the relative remainder $O(T^{-\delta_H})$ there, but not a formula for $C_H$. At $H=1/2$ (1) is the reflection principle.
* **Ingredients that are not new.** The stationary log-time (Lamperti) covariance is classical (see e.g. [Krug (1998), Markov Process. Relat. Fields 4, 509–516, zbMATH 1275424](https://zbmath.org/1275424)). Identifying a persistence rate with the leading eigenvalue of a killed transition operator is the approach of [Aurzada, Mukherjee and Zeitouni, arXiv:1703.06447](https://arxiv.org/abs/1703.06447) for Markov chains. The Jentzsch–Krein–Rutman theorem for compact operators with positive kernels, the Feldman–Hájek criterion for Gaussian densities and Cameron–Martin shifts are used as standard tools.
* **What this writeup adds.** A compact Markov realization of the log-time process for every $0<H<1$, including the mixed-sign case $H>1/2$ via two filtered coordinates, a strictly positive Hilbert–Schmidt killed semigroup, and from it the equivalent with a positive constant and a relative power saving. For $1/2<H<1$ this also gives $p(T)\asymp T^{-(1-H)}$, which was not in the literature found by the campaign review. The [supporting note](supporting/fractional/moving.md) extends this to integer observations and barriers $\lvert b(t)\rvert\le Ct^{H-\epsilon}$ observed from time one.

**Reproducibility.** The mathematical argument uses no numerical computation. The bundled Lean replay checks the complete theorem and both extensions.
