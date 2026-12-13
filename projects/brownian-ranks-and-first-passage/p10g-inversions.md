# Persistence of the inversion number

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r021.md)

Start $N$ independent standard Brownian particles in increasing order and put
$$
 I(t)=\sum_{i<j}\mathbf1_{\{X_i(t)>X_j(t)\}},\qquad
 \mu_N=\frac{N(N-1)}4,\qquad
 \sigma_N^2=\frac{N(N-1)(2N+5)}{72}.
$$
Write $b_m(N)$ for the decay exponent of the probability of $I(s)<m$ through time $t$, meaning $t^{-b_m(N)+o(1)}$ for fixed $N$. The exponents apply also to [Ben-Naim's random sequential lattice model](https://arxiv.org/abs/1010.2563), in which one uniformly chosen particle makes a fair unit step per time increment $1/N$.

**Proposed theorem.** When $(m-\mu_N)/\sigma_N\to z$ is finite,
$$
 b_m(N)\longrightarrow \Xi(-z),\qquad
 \Xi(a)=-\lim_{T\to\infty}T^{-1}\log\Pr\{G(s)>a,\ 0\le s\le T\},
$$
where $G$ is continuous stationary centered Gaussian with covariance
$$
        R(s)=\frac6\pi\arcsin\big(e^{-|s|/2}/2\big).
$$
For $\Lambda(a)$ the principal decay rate of the ordinary stationary Ornstein–Uhlenbeck process of covariance $e^{-|s|/2}$ above $a$, set
$$
     J=\frac12\int_0^\infty R(s)\,ds
       =\frac6\pi\int_0^{1/2}\frac{\arcsin u}{u}\,du<1.
$$
For every finite $a$,
$$
            \Xi(a)\ge\Lambda(a)/J>\Lambda(a).
$$
Thus the scaling in [Ben-Naim (2010), Eq. (27)](https://arxiv.org/pdf/1010.2563#page=6) holds. The proposed exact scaling function in (28) and Fig. 6, reiterated by [Ben-Naim and Krapivsky, Eq. (51) and Fig. 13](https://arxiv.org/pdf/1306.2990), is strictly too small throughout the window. Indeed (28) gives precisely $\Lambda(-z)$ by the parabolic cylinder equation. At $z=0$ the limit is at least $1/(2J)>1/2$, and at $z=-1$ it exceeds one. In particular for all sufficiently large $N$ in the latter regime the mean passage time is finite.

The equivalents at the two ends of the scaling function are
$$
 \Xi(-z)\sim
 \begin{cases}
       z^2/(8J), & z\to-\infty,\\
       (\sqrt3/\pi)z\varphi(z),& z\to+\infty,
 \end{cases}
$$
where $\varphi$ is the standard normal density. These replace both constants in (29). The particle limit here precedes the limit in $z$.

## 1. The cone and the two clocks

Take $1\le m\le N(N-1)/2$. The open survival cone requires fewer than $m$ pairs $i<j$ with $x_i\ge x_j$. It is a connected Lipschitz epigraph in direction $v=(1,2,\ldots,N)$. Indeed along $x+tv$ the threshold for $t$ is the $m$th largest of $(x_i-x_j)/(j-i)$, restricted, for example, to $x\perp v$. Counting strict inversions instead gives its closure. Simultaneous distinct pair equalities are polar, and a single tie is crossed immediately.

Apply the [stationary transfer argument](p10c-rank-persistence.md#1-a-dimension-free-transfer) to this epigraph. In particular, if $Q_N(T)$ is survival on $[0,T]$ for independent stationary Ornstein–Uhlenbeck coordinates of covariance $e^{-|s|/2}$,
$$
              e^{-(T+4)b_m(N)}\le Q_N(T)\le e^{-T b_m(N)}.             \tag{1}
$$
The [lattice transfer](p10c-rank-persistence.md#4-transfer-of-the-powers-to-lattice-walks) works with direction $v$ as well. A perturbation bounded by $r$ in sup norm can always be compensated for survival by adding $2rv$, since this increases all successive differences by $2r$. One can get from the fixed ordered start to a small ball about $Rv$ at any large fixed scale $R$ by moving the particles to the right in descending index order, stopping each near its target. The doubling argument inside the epigraph then applies, giving the same exponent for either treatment of ties.

## 2. A functional central limit theorem

Use stationary Ornstein–Uhlenbeck coordinates $X_i$ on a fixed $[0,T]$. Write $f(x)=\Phi(x)-1/2$ with $\Phi$ the standard normal distribution function. The linear part of the inversion count at time $s$ is
$$
 A_N(s)=\sum_{i=1}^N (N+1-2i) f(X_i(s)).
$$
In fact the pair kernel left after subtracting the mean and this projection is
$$
 h(x,y)=\mathbf1_{x>y}-1/2-f(x)+f(y),
$$
with expectation zero in either variable separately against Gaussian measure. Write $D_N=I-\mu_N-A_N$. For any fixed integer $p\ge1$,
$$
      \mathbf E |D_N(s)|^{2p}\le C_p N^{2p}.
$$
Indeed any product of $2p$ kernels in the expansion vanishes in expectation if an index occurs just once. The remaining products involve at most $2p$ distinct indices and all kernels are bounded.

The projected process $A_N/\sigma_N$ converges in law in $C[0,T]$ to $G$. For two standard normals $X,Y$ of correlation $r$ the covariance of $f(X),f(Y)$ is $(2\pi)^{-1}\arcsin(r/2)$, by subtracting independent standard normal variables from $X$ and $Y$ and using the Gaussian quadrant formula. Now $\sum_i (N+1-2i)^2=N(N^2-1)/3$ and the largest normalized coefficient is $O(N^{-1/2})$, giving the finite-dimensional result by the triangular-array central limit theorem. The fourth moment of an increment of the normalized sum is at most $C |s-t|^2$ by independence, centering, the Lipschitz bound on $f$ and Gaussian fourth moments. This gives tightness.

We have $\sup_{s\le T}|D_N(s)|/\sigma_N\to0$ in probability. On a grid with step at most $N^{-12}$ and $O_T(N^{12})$ intervals, the moment estimate with $p=14$ and the union bound give this at all grid points. For one pair, the probability of a tie anywhere in a grid interval is $O(N^{-6})$ by reflection applied to the Ornstein–Uhlenbeck difference, using its bounded initial density. For four disjoint pairs the events are independent, so with probability tending to one no interval contains ties of four disjoint pairs, since $N^{12} N^8 (C N^{-6})^4=o(1)$. In each interval the graph of pairs having a tie then has at most $6N$ edges, since the endpoints of a maximal matching cover them. Thus the oscillation of $I$ in any grid interval is $O(N)$ on this event. Tightness controls the oscillation of $A_N/\sigma_N$. This proves the claimed uniform estimate without requiring continuity of the inversion statistic.

The maximum of $G$ on a compact interval has no atoms and has positive probability of lying below any fixed finite level. Regress on the first value, whose coefficient stays bounded below by a positive constant, as in [the rank proof](p10c-rank-persistence.md). Thus by symmetry $Q_N(T)$ tends to $\Pr(\min_{s\le T}G(s)>-z)$. Inequality (1) now proves existence and equality of the two limiting rates by the same squeeze as in the rank proof. In particular the limiting survival probability itself satisfies (1) with exponent $\Xi(-z)$.

## 3. Strict separation and the two tails

In the arcsine expansion $R(s)=\sum_{j\ge1} c_j e^{-j|s|/2}$, all coefficients are nonnegative, their sum is one and $c_3>0$. Hence $J=\sum_j c_j/j<1$. Apply [the weighted Gaussian comparison](p10c-rank-persistence.md#3-strict-separation-from-the-circular-cone-prediction). Explicitly, move all mass beyond $M$ to $M$, increasing the covariance. Slepian comparison gives a lower bound for $\Xi(a)$ by the killing rate of the finite vector of independent Ornstein–Uhlenbeck coordinates of speeds $j$ in $v\cdot x>a$, where $v_j$ is the square root of the modified mass. Weighted Cauchy–Schwarz bounds the gradient energy below by the energy in direction $v$ divided by $\sum_j v_j^2/j$. Gaussian slicing gives $\Lambda(a)$ in the numerator. Sending $M\to\infty$ proves the comparison.

For $a\to+\infty$, $\Lambda(a)\ge a^2/8-1/4$ by conjugation with the square root of the Gaussian density. For the matching upper bound on $\Xi$ let $T,A>0$ be fixed, $J_A=\frac12\int_0^A R(s)ds$, and tilt by $\exp(\theta Y-\theta^2\mathbf E Y^2/2)$, where
$$
       Y=\int_{-A}^{T+A}G(s)ds,\qquad
       \theta=(1+\epsilon)a/(4J_A).
$$
On $[0,T]$ the mean increases by at least $(1+\epsilon)a$ while covariance is unchanged. Hence the tilted probability of survival tends to one. The entropy cost is $\theta^2\mathbf E Y^2/2\le 2J(T+2A)\theta^2$. If the tilted survival probability is $p$ and the original one is $q$, the binary relative entropy bound gives $p\log(1/q)\le 2J(T+2A)\theta^2+\log 2$. Since $\Xi(a)T\le\log(1/q)$ by (1), taking $a\to\infty$, then $T\to\infty$, $A\to\infty$ and $\epsilon\downarrow0$ gives the desired upper bound.

Finally $R(s)=1-(\sqrt3/\pi)|s|+O(s^2)$ at zero and $R(s)<1$ elsewhere. By [Pickands’ theorem](https://arxiv.org/abs/0904.3832) on a fixed interval, with local exponent one and Pickands constant one,
$$
     \Pr\{\max_{[0,T]} G>z\}\sim T(\sqrt3/\pi) z\varphi(z).
$$
By symmetry, (1) bounds $\Xi(-z)$ between the negative logarithm of the complementary probability divided by $T+4$ and by $T$. First send $z\to\infty$, then $T\to\infty$, completing the proof.

For thresholds outside the central window see the [lower regimes](supporting/inversions/hard.md), [upper regimes](supporting/inversions/upper.md) and [full reversal and its neighborhoods](p10h-reversal.md). See also [the source comparison](supporting/inversions/PRIOR.md).

## Prior work and what is new

* **Source.** [E. Ben-Naim (2010), *On the mixing of diffusing particles*, Phys. Rev. E 82, 061103](https://arxiv.org/abs/1010.2563): scaling variable $z=(m-\langle m\rangle)/\sigma$ with the steady-state mean (4) and variance (8) of the Mahonian law, the scaling form (27), the cone prediction $D_{2\beta}(-z)=0$ in (28) with $\beta(0)=1/2$, $\beta(-1)=1$, the tails (29), and the statements after Fig. 6 that simulations "strongly suggest" the cone scaling function is exact and that the mean passage time at $z=-1$ is infinite. [Ben-Naim and Krapivsky, arXiv:1306.2990](https://arxiv.org/abs/1306.2990), Eq. (51) and the discussion of Fig. 13, state that "the cone approximation predicts the exact scaling function". Both papers also state (Ben-Naim 2010, §VII) that the circular cone gives rigorous lower bounds for the exponents at every finite $N$ (Faber–Krahn type isoperimetry); granting convergence of the finite-$N$ cone values to (28), this already gives the non-strict inequality $\Xi(-z)\ge\Lambda(-z)$ once the limit exists.
* **Ingredients that are not new.** The Hoeffding projection of Kendall's statistic onto single observations, Sheppard's quadrant formula, the triangular-array central limit theorem, Slepian's inequality, Gross's logarithmic Sobolev inequality, Pickands' theorem ([Michna, arXiv:0904.3832, Theorem 4](https://arxiv.org/abs/0904.3832)) with the classical value $H_1=1$, and the classical ordered-chamber exponent $N(N-1)/4$. The dimension-free transfer (1), the Gaussian energy comparison and the lattice transfer are taken from [the rank proof](p10c-rank-persistence.md).
* **What this writeup adds.** A proof that the large-$N$ limit of the exponents in the central window exists and equals the persistence rate $\Xi(-z)$ of the Gaussian process with covariance $(6/\pi)\arcsin(e^{-|s|/2}/2)$; the strict bound $\Xi\ge\Lambda/J$ with $J\approx0.9692$, so the predicted function (28) is strictly too small everywhere and the mean passage time at $z=-1$ is finite for large $N$; the corrected tail constants $z^2/(8J)$ and $(\sqrt3/\pi)z\varphi(z)$ in place of (29); and, in the supporting notes, the lower-threshold regimes, the logarithmic upper tail and the relative Gaussian equivalent. The campaign review found no earlier proof of these statements (searches recorded in the [review report](../../review/reports/r021.md)).

**Reproducibility.** The proof uses no computation and none is bundled. The constants $J\approx0.96920$, $1/(2J)\approx0.5159$ and $R'(0)=-\sqrt3/\pi$ were recomputed independently during the review.
