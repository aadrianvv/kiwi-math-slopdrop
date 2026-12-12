# The first simultaneous negative time from arbitrary nonnegative starts

Let $B_i$ be independent standard Brownian motions. For $1\le i\le N$ start particle $i$ at $x_i\ge0$, with at least one $x_i>0$, and let $\sigma_i>0$ be arbitrary. All the parameters can vary with $N$. Put
$$
 \tau_N=\inf\{t>0:x_i+\sigma_i B_i(t)<0\text{ for every }i\},
 \qquad M=\max_i x_i/\sigma_i.
$$
Write $\beta=\beta_1(N)$ for the fixed-dimensional survival exponent and $r_N=K(1)N^2 2^{-N}$. By [the rare-event theorem](rare.md), $\beta\sim r_N$.

**Corollary.** Uniformly for $t\ge0$, for all the indicated starts and variance rates, as $N\to\infty$,
$$
       \Pr(\tau_N>t)=(1+t/M^2)^{-\beta}\big[1+O(N^3 2^{-N})\big].      \tag{1}
$$
In particular, whenever $r_N\log(1+t_N/M^2)\to s\in[0,\infty]$, the survival probability tends to $e^{-s}$, with $e^{-\infty}=0$. Equivalently $r_N\log(1+\tau_N/M^2)$ converges in law to a mean-one exponential. The relative estimate (1) retains the exact exponent, which matters on arbitrarily long horizons.

**Scope.** [Humbert and Raschel, p. 3, first two open problems](https://arxiv.org/pdf/2411.17023#page=3) ask for joint time and dimension asymptotics, and separately for the analogue of their (2) with individual variances. Their (1) permits starts with negative components as long as one is positive. Estimate (1) here treats the full nonnegative range, including zeros, without upper or lower comparability assumptions. For the individual-variance question with independent particles, dividing each coordinate by $\sigma_i$ preserves the orthant exactly for any starting configuration. Thus their fixed-dimensional formula is $V_N((x_i/\sigma_i)_i)t^{-p_N/2}(1+o(1))$ with the same $p_N=2\beta$ as for unit variances, writing $p_N$ here in their notation. Taking $t\to\infty$ first in (1) also gives $V_N((x_i/\sigma_i)_i)=M^{2\beta}[1+O(N^3 2^{-N})]$ for nonnegative starts with their normalization in (2). These conclusions use independence and zero drift.

## Proof

Divide by the individual standard deviations and then rescale space by $M$ and time by $M^2$. The new starts $y_i$ lie in $[0,1]$ with some $y_j=1$. Below $t$ denotes the rescaled time. The open and closed negative orthants give the same first time almost surely. Indeed a first contact occurs at positive time, simultaneous zeros are polar, and the coordinate at zero crosses immediately.

First take $t_*=N2^N$. The probability $\delta$ of failure by $t_*$ satisfies $\delta=O(N\beta)$. Up to $e^{-N}$ the particle starting at one suffices, with probability of a zero at most $2\overline\Phi(e^{N/2})$ by reflection. On $[e^{-N},t_*]$ remove all initial offsets, which can only increase failure. In time $v=\log t$, the processes $e^{-v/2}B_i(e^v)$ are independent stationary Ornstein–Uhlenbeck processes. Write $Q(T)$ for their probability of avoiding the orthant through time $T$ in this clock. By [the transfer inequality](ranks.md#1-a-dimension-free-transfer),
$$
             e^{-(T+4)\beta}\le Q(T)\le e^{-T\beta}.
$$
Thus the additional probability is at most $1-Q(N+\log t_*)=O(N\beta)$. This already proves the relative estimate for $t\le t_*$.

At $t_*$ divide all positions by $\sqrt{t_*}$. Relative to standard Gaussian measure $\mu$ in $N$ dimensions the unconditioned density $g$ has
$$
 \|g-1\|_2^2=\exp\left(\sum_i y_i^2/t_*\right)-1=O(2^{-N}).
$$
Let $f$ be the subprobability density at the same time with survival imposed. Then $0\le f\le g$, $\int f\,d\mu=1-\delta$, and $\|f-1\|_2\le 2\|g-1\|_2+\sqrt\delta$. Indeed for $d=g-f$ we have $0\le d\le g$, so $\|d\|_2^2\le\delta+\|d\|_2\|g-1\|_2$.

For $t>t_*$ set $T=\log(t/t_*)$ and denote by $K_T$ the killed Ornstein–Uhlenbeck semigroup of the transfer argument. The exact survival probability is $\langle f,K_T1\rangle$. Since $\|K_T\|_{2\to2}=e^{-\beta T}$ and $Q(T)=\langle 1,K_T1\rangle$,
$$
 \|K_T1-Q(T)\|_2^2\le e^{-2\beta T}-Q(T)^2\le8\beta e^{-2\beta T}.
$$
Cauchy–Schwarz gives
$$
 \langle f,K_T1\rangle
    =(1-\delta)Q(T)+O\big((\sqrt\delta+2^{-N/2})\sqrt\beta\ e^{-\beta T}\big)
    =e^{-\beta T}[1+O(N\beta)].
$$
Since $|T-\log(1+t)|\le\log t_*+1=O(N)$, restoring the original time proves (1).
