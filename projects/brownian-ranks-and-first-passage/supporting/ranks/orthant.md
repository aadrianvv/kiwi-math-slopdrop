# The first simultaneous negative time from arbitrary nonnegative starts

Let $B_i$ be independent standard Brownian motions. For $1\le i\le N$ start particle $i$ at $x_i\ge0$, with at least one $x_i>0$, and let $\sigma_i>0$ be arbitrary. All the parameters can vary with $N$. Put
$$
 \tau_N=\inf\{t>0:x_i+\sigma_i B_i(t)<0\text{ for every }i\},
 \qquad M=\max_i x_i/\sigma_i.
$$
Write $\beta=\beta_1(N)$ for the fixed-dimensional survival exponent and $r_N=K(1)N^2 2^{-N}$. By [the rare-event theorem](../../p10d-orthant-hitting.md), $\beta\sim r_N$.

**Corollary.** Uniformly for $t\ge0$, for all the indicated starts and variance rates, as $N\to\infty$,
$$
       \Pr(\tau_N>t)=(1+t/M^2)^{-\beta}\big[1+O(N^3 2^{-N})\big].      \tag{1}
$$
In particular, whenever $r_N\log(1+t_N/M^2)\to s\in[0,\infty]$, the survival probability tends to $e^{-s}$, with $e^{-\infty}=0$. Equivalently $r_N\log(1+\tau_N/M^2)$ converges in law to a mean-one exponential. The relative estimate (1) retains the exact exponent, which matters on arbitrarily long horizons.

See [the refined time scale](start-scale.md) for a relative $O(\beta)$ error using the sum of standardized starts, and the final section below for signed starts.

**Scope.** [Humbert and Raschel, p. 3, first two open problems](https://arxiv.org/pdf/2411.17023#page=3) ask for joint time and dimension asymptotics, and separately for the analogue of their (2) with individual variances. Their (1) permits starts with negative components as long as one is positive. Estimate (1) here treats the full nonnegative range, including zeros, without upper or lower comparability assumptions. For the individual-variance question with independent particles, dividing each coordinate by $\sigma_i$ preserves the orthant exactly for any starting configuration. Thus their fixed-dimensional formula is $V_N((x_i/\sigma_i)_i)t^{-p_N/2}(1+o(1))$ with the same $p_N=2\beta$ as for unit variances, writing $p_N$ here in their notation. Taking $t\to\infty$ first in (1) also gives $V_N((x_i/\sigma_i)_i)=M^{2\beta}[1+O(N^3 2^{-N})]$ for nonnegative starts with their normalization in (2). These conclusions use independence and zero drift.

## Proof

Divide by the individual standard deviations and then rescale space by $M$ and time by $M^2$. The new starts $y_i$ lie in $[0,1]$ with some $y_j=1$. Below $t$ denotes the rescaled time. The open and closed negative orthants give the same first time almost surely. Indeed a first contact occurs at positive time, simultaneous zeros are polar, and the coordinate at zero crosses immediately.

First take $t_*=N2^N$. The probability $\delta$ of failure by $t_*$ satisfies $\delta=O(N\beta)$. Up to $e^{-N}$ the particle starting at one suffices, with probability of a zero at most $2\overline\Phi(e^{N/2})$ by reflection. On $[e^{-N},t_*]$ remove all initial offsets, which can only increase failure. In time $v=\log t$, the processes $e^{-v/2}B_i(e^v)$ are independent stationary Ornstein–Uhlenbeck processes. Write $Q(T)$ for their probability of avoiding the orthant through time $T$ in this clock. By [the transfer inequality](../../p10c-rank-persistence.md#1-a-dimension-free-transfer),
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

## Arbitrary signs and the initial survival factor

Keep the independent positive variance rates, now requiring only that some initial position be positive, as in [Humbert and Raschel (1)](https://arxiv.org/pdf/2411.17023#page=1). Let
$$
          L=\max_i |x_i|/\sigma_i,\qquad
          q_N=\Pr_x(\tau_N>L^2).
$$
There is an absolute $c>0$ such that, uniformly in these starts, the rates and $t\ge L^2$,
$$
        \Pr_x(\tau_N>t)
        = q_N (t/L^2)^{-\beta}[1+O(e^{-cN})].                        \tag{2}
$$
This specifies the conditional long-time profile even when $q_N$ is arbitrarily small. For general configurations it leaves the probability of surviving the initial interval to be evaluated. In particular with $y_i=x_i/\sigma_i$, the prefactor in Humbert and Raschel (2) satisfies
$$
                   V_N(y)=q_N L^{2\beta}[1+O(e^{-cN})].
$$

We prove (2) after normalizing $L=1$ and all variances to one. Write $Z$ for the position vector at time one given survival through that time. The key estimate is
$$
                   \sup_i\mathbf E\exp(c_0 Z_i^2)\le C               \tag{3}
$$
for absolute $c_0>0,C<\infty$, independent even of the starting point in the specified range.

**Conditioning one coordinate.** First impose survival only on a finite grid of positive times through time one, including one. Given the other paths, the remaining Brownian motion $Y$ from some $y\in[-1,1]$ is constrained to be positive on a deterministic subset of this grid. If the subset is empty the bound is immediate. Otherwise let $s>0$ be its first time. The conditional endpoint lies in stochastic order between the unconditioned endpoint and the endpoint conditioned on positivity throughout $[s,1]$.

To check this, at any finite list of times the Brownian values conditioned on any subset of positivity tests form a Markov chain with stochastically increasing transitions. Given the previous value $z$, the next density at $w$ is proportional to the free Gaussian transition density from $z$ times a nonnegative function of $w$ only, incorporating the current and future tests. The ratio for two ordered $z$ is increasing in $w$. Thus sequential sampling by independent uniform quantiles makes all values increasing functions of the uniforms. Product association shows that adding any further positivity tests increases the endpoint in stochastic order. Refine the added tests to a dense set in $[s,1]$ and use immediate crossings. The limiting conditioning has positive probability.

For the upper comparison, let $h=1-s$ and $U=Y(s)$. Given $U=w>0$, the probability of staying positive until one is $2\Phi(w/\sqrt h)-1\asymp\min(1,w/\sqrt h)$ for $h>0$. Thus under the interval conditioning the probability of $U>v/2$ for $v\ge4$ is at most
$$
            C\Pr(U>v/2)/\Pr(U>1)\le C e^{-c v^2},
$$
using $U\sim N(y,s)$ with $y\le1,s\le1$ and the normal tail ratio. This also handles $s=1$. For $0<w\le v/2$ and $0<h\le1$, the probability of survival and an endpoint above $v$ given $U=w$ is
$$
    \int_v^\infty\varphi_h(z-w)(1-e^{-2wz/h})\,dz
         \le C e^{-c v^2}\min(1,w/\sqrt h),
$$
where $\varphi_h$ is the centered Gaussian density of variance $h$. Indeed use $z\le2(z-w)$ in the integral and bound the parenthesis both by one and by $2wz/h$. This gives the desired upper tail. The lower tail is bounded by the unconditioned Gaussian tail. All bounds are independent of the tested subset, so integrate over the other paths under the conditioning, then pass to dense grids. This proves (3).

**Mixing after survival.** Take $t_*=N2^N$. Given survival through one, the chance of failure on $[1,t_*]$ is $O(e^{-cN})$. By association of Brownian increments on finite grids and then passage to dense grids, this conditional probability is no larger than the unconditional probability of failure on that interval. Cover it by $O(N)$ dyadic intervals $[u,2u]$. On each, every individual coordinate has probability bounded below by an absolute positive constant of staying positive throughout. This follows by scaling since its initial offset divided by $\sqrt u$ is at least $-1$. Independence gives the exponential estimate.

Given just survival through one, the density $g$ of the position divided by $\sqrt{t_*}$ at time $t_*$ is a mixture, relative to standard Gaussian measure, of normals with means $Z/\sqrt{t_*}$ and covariance $(1-1/t_*)I$. Jensen's inequality and Gaussian integration give
$$
  \|g\|_2^2\le (1-t_*^{-2})^{-N/2}
                      \mathbf E\exp\left(\frac{\|Z\|^2}{t_*+1}\right)
                    =1+O(N/t_*).
$$
For the last estimate use convexity to bound the exponential by the average of $\exp(N Z_i^2/(t_*+1))$ and apply (3). Thus $\|g-1\|_2=O(2^{-N/2})$. Imposing survival also to $t_*$ reduces the density by a nonnegative function of integral $O(e^{-cN})$. The same density and killed semigroup estimates as for (1) now give (2) for $t\ge t_*$. For $1\le t\le t_*$ use the exponential failure bound and $\beta\log t_*=O(N\beta)$. This proves (2).

**An explicit transition.** In standardized coordinates take one particle at $a>0$ and all others at $-1$, with $a\le1$ allowed to vary arbitrarily with $N$. Here
$$
               q_N\sim 2\Phi(a\sqrt{2\log N})-1                       \tag{4}
$$
uniformly in $a$, even when the right side vanishes in the limit. To see the upper bound, the positive starter must survive until time one or the first hit of zero by any other particle, whichever comes first. The reciprocal square root of this time has law $W=\max(1,|G_1|,\ldots,|G_{N-1}|)$ for independent standard normals, by reflection. Writing $F(v)=2\Phi(v)-1$, we obtain $q_N\le\mathbf EF(aW)\le F(a\mathbf EW)$ by concavity. The union bound on normal tails gives $\mathbf EW\le(1+o(1))\sqrt{2\log N}$ by integration, so concavity and $F(0)=0$ give the uniform relative upper bound.

For fixed $\epsilon>0$ set $s=(1+\epsilon)/(2\log N)$. Choose $b>0$ so small that $(1+b)^2<1+\epsilon$. A negative starter has probability at least $c_b\overline\Phi((1+b)/\sqrt s)$ to be above $b$ at time $s$ and stay positive through time one. Multiplying by $N-1$ gives a quantity tending to infinity. Thus with probability $1-o(1)$ some negative starter does this, independently of survival of the positive starter through $s$. Consequently $q_N\ge(1-o(1))F(a/\sqrt s)$. Concavity yields a uniform ratio at least $(1+\epsilon)^{-1/2}-o(1)$ to the proposed expression. Send $\epsilon$ to zero to get (4).

By monotonicity (4) also implies $q_N\to1$ whenever $M\sqrt{\log N}/L\to\infty$, where $M=\max_i x_i/\sigma_i$. Conversely (4) shows why the initial factor cannot be dropped uniformly with signed starts.
