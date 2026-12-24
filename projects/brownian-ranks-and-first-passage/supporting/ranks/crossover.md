# Survival curves from deterministic starts

We use the Brownian rank problems and notation of [the main proof](../../p10c-rank-persistence.md). Here the observation horizon and the particle count can grow together. The time scales below specify the dependence on the initial configuration in the scaling questions of [Ben-Naim and Krapivsky (2010), Eq. (18) and the discussion of Fig. 8](https://arxiv.org/abs/1009.0239). We also obtain joint lattice limits and exact tails for the limiting curves. Earlier quantile limit theorems already imply the Brownian equal-start origin curve, see [the priority notes](PRIOR.md).

## 1. Origin in the central window

Suppose
$$
 \frac{n-N/2}{\sqrt N}\longrightarrow z\in\mathbb R,\qquad
 x_{i,N}\in[a,b]\subset(0,\infty),\qquad
 \frac1N\sum_{i=1}^N x_{i,N}\longrightarrow \mu.
$$
Write $S_N(t)$ for the probability of at least $n$ particles being positive at every time through $t$, from these deterministic starts. Let $G$ be the continuous stationary standard Gaussian process of covariance $R(s)=(2/\pi)\arcsin(e^{-|s|/2})$. For every fixed $u>0$,
$$
 S_N(Nu)\longrightarrow
 S(u)=\Pr\left\{G(s)+\sqrt{2/\pi}\,\mu e^{-s/2}>2z
                         \text{ for all }s\le\log u\right\}.       \tag{1}
$$
In particular the curve for equal starts is obtained by taking their common value for $\mu$. A common rescaling of the original starts by $d_N>0$ replaces $Nu$ on the left by $d_N^2 Nu$.

To prove this fix $0<\delta<u$. Write $g(v)=2\mathbf1_{v>0}-1$. At physical time $Nv$, $\delta\le v\le u$, the mean of the sum of signs divided by $\sqrt N$ is
$$
 \frac1{\sqrt N}\sum_{i=1}^N\left[2\Phi\left(\frac{x_{i,N}}{\sqrt{Nv}}\right)-1\right]
 \longrightarrow \sqrt{2/\pi}\,\mu/\sqrt v
$$
uniformly by Taylor expansion. The centered process has finite-dimensional limit $G(\log v)$, by the bounded summand central limit theorem, Brownian scaling and the Gaussian quadrant formula. Indeed the starting offsets divided by $\sqrt N$ vanish uniformly.

For tightness, the probability a single sign changes in a subinterval of length $h$ in scaled time is $O_\delta(\sqrt h)$ by the bounded density at the subinterval start and the expected maximum displacement. The dyadic chaining argument in [the short-window proof, §3](../../p10d-orthant-hitting.md#3-a-vanishing-fractional-gap) with $M=N$ gives a vanishing expected modulus for the normalized centered sums in the successive limits $N\to\infty$, mesh tending to zero. That argument only uses independence and the uniform per-path bound. Equivalently compare infima on finite grids to the full infimum, with the same error. Signs on a dense set with endpoints suffice as in [the main proof, §2](../../p10c-rank-persistence.md#2-finite-intervals). The limiting minimum on a compact interval has no atoms by regression on the first Gaussian value, unchanged by adding a deterministic continuous function. The threshold is $(2n-N)/\sqrt N\to 2z$. This proves convergence of survival on $[\delta,u]$ in scaled time. Sending $\delta$ to zero and applying [the early-time estimate (9)](../../p10d-orthant-hitting.md#5-joint-time-and-dimension-limits) proves (1).

## 2. Bulk leadership

The initial leader has position zero and the $N-1$ rivals have positions $-\ell_N d_{i,N}$, where $\ell_N>0$ and $0\le d_{i,N}\le b$. Assume
$$
 \frac nN\longrightarrow x\in(0,1),\qquad
 \frac1{N-1}\sum_{i=1}^{N-1}\delta_{d_{i,N}}\Rightarrow\nu,
 \qquad \nu(\{0\})<x .
$$
For instance, consecutive sites with the tag at the right end give $\ell_N=N$ and $\nu$ uniform on $[0,1]$. Let $P_N(t)$ be the chance of remaining among the rightmost $n$ through time $t$. Write $X$ for a stationary standard Ornstein–Uhlenbeck process with covariance $e^{-|s|/2}$. Define $a_\nu(s)$ by the unique solution of
$$
              \int\overline\Phi(a_\nu(s)+d e^{-s/2})\,\nu(dd)=x,
              \qquad \overline\Phi=1-\Phi.
$$
This function is continuous by strict monotonicity in the quantile variable and continuity of the integral. For fixed $u>0$,
$$
 P_N(\ell_N^2 u)\longrightarrow
 P(u)=\Pr\{X(s)>a_\nu(s)\text{ for all }s\le\log u\}.              \tag{2}
$$

Rescale by $\ell_N$ so the initial gaps are $d_{i,N}$. On every compact time interval $[\delta,u]\subset(0,\infty)$, the $n$th largest rival converges uniformly in probability to $b_\nu(v)=\sqrt v\,a_\nu(\log v)$. To see this, at fixed times the expected proportions exceeding $b_\nu(v)\pm\epsilon/2$ lie strictly on either side of $x$ in the limit, with a uniform positive separation by compactness. Take finitely many short intervals so the boundary changes by less than $\epsilon/4$ on each and the chance of any one particle moving by more than $\epsilon/4$ there is less than a quarter of the separation. At each left endpoint the empirical counts at the two comparison levels concentrate about their expectations, as do the counts of particles moving too much, by independence and the variance bound. This proves the uniform claim. Apply the same no-atom argument to the tag minus the limiting boundary in logarithmic time.

For early times, choose $c>0$ with $\nu([0,2c])<x$. By weak convergence, for some $\eta>0$ at most $(x-2\eta)N$ rivals have starting gap at most $2c$ eventually. Failure by $\delta$ requires either the tag to fall by $c$ or at least $\eta N$ rivals to rise by $c$. The first probability and the expected fraction in the second event tend to zero uniformly as $\delta\downarrow0$ by Brownian scaling. This proves (2) including the initial interval.

## 3. Uniform control of the tails

There are constants bounded away from zero and infinity, independent of all sufficiently large $N$ and all $u\ge1$, such that
$$
       S_N(Nu)\asymp u^{-\beta_n(N)},\qquad
       P_N(\ell_N^2 u)\asymp u^{-\gamma_n(N)}.                        \tag{3}
$$
In particular $S(u)\asymp u^{-\Theta(2z)}$ and $P(u)\asymp u^{-\Lambda(\Phi^{-1}(1-x))}$ for $u\ge1$. The ratios of negative log survival to $\log u$ converge to these same exponents along **any** joint limit $u,N\to\infty$ in the respective regimes.

For either problem let $t_0$ denote the crossover time $N$ or $\ell_N^2$. The chance of survival to $t_0$ is bounded below by a positive constant. Indeed for a sufficiently small fixed $v_0\in(0,1)$, the early-time estimates above give survival to $v_0t_0$ with probability at least $1/2$. On $[v_0t_0,t_0]$ remove all initial offsets, which makes the survival event smaller. This unshifted event is exactly stationary survival for time $\log(1/v_0)$ in the logarithmic clock, bounded below uniformly by [the transfer inequality](../../p10c-rank-persistence.md#1-a-dimension-free-transfer) and boundedness of the exponents. The two events are positively associated. On finite time grids both are increasing in all independent Brownian increments, reversing the sign of rival increments in the leadership problem. Apply the product-measure correlation inequality and pass to dense grids, since boundary contacts are crossed immediately as in the main proof. The same argument for $[0,t_0]$ and $[t_0,t_0u]$ gives the lower bounds of (3).

For the upper bounds discard survival before $t_0$. In the origin problem the density of the positions at $t_0$ divided by $\sqrt{t_0}$ relative to standard Gaussian measure has $L^2$ norm $\exp(\sum_i x_{i,N}^2/(2N))\le e^{b^2/2}$. In leadership, improve the tag's position by putting all initial rivals at $-b\ell_N$ and translating all initial positions by $b\ell_N$. Only the tag is then shifted from zero, so the same $L^2$ bound holds. Apply Cauchy–Schwarz and the killed semigroup operator norm $e^{-\lambda\log u}$ from [the main proof, §1](../../p10c-rank-persistence.md#1-a-dimension-free-transfer). This proves (3).

Both limiting curves are continuous on $(0,\infty)$ by compact-interval continuity and the early-time bounds. They tend to one at zero and vanish at infinity. Consequently the convergence in (1) and (2) is uniform in $u>0$ by monotonicity. The estimates in (3) give relative bounds even far into the tails.

## 4. Random sequential lattice walks

For the model of [Ben-Naim and Krapivsky, §II](https://arxiv.org/abs/1009.0239), take one uniformly chosen coordinate for a symmetric unit step at each time increment $1/N$. For deterministic positive **integer** starts as in §1, (1) holds with
$$
                          \mu\quad\text{replaced by}\quad \mu-\tfrac12
$$
for the strict positivity condition $x_n(t)>0$ in §II. For weak positivity the replacement is $\mu+1/2$, by adding one to each integer start. This distinction matters here because the simulation discussion in §III also refers to counting particles with $x<0$. For leadership with $\ell_N\to\infty$, (2) holds unchanged, including for consecutive integer sites. These statements concern convergence of the survival curves, uniformly in $u>0$ in absolute error. The relative bounds in (3) were proved for Brownian motion.

In particular for the starts $x_i=1$ of §III the nonconstant curve has physical time scale $N$, with effective starting height $1/2$ under strict positivity and $3/2$ under weak positivity. For the consecutive leadership starts of §VI the time scale is $N^2$. With the time unit of §II both survival probabilities therefore tend to one at each fixed physical time. A nontrivial interpretation of the full-curve scaling requires time rescaling alongside the rank scaling.

First Poissonize to independent continuous-time rate-one walks. For one such walk $Y$ from zero put $p_t(j)=\Pr(Y(t)=j)$. Then
$$
 p_t(j)=\frac1{2\pi}\int_{-\pi}^{\pi}e^{-t(1-\cos v)} e^{-ijv}\,dv,
 \qquad \sup_j p_t(j)\ll t^{-1/2},\qquad
 p_t(j)\sim(2\pi t)^{-1/2}
$$
as $t\to\infty$ for each fixed $j$, by Fourier inversion and Gaussian domination after scaling. For integer $d\ge1$ symmetry gives
$$
   \Pr(d+Y(t)>0)=\frac12+\frac12p_t(0)+\sum_{j=1}^{d-1}p_t(j).
$$
This gives the stated correction in the rescaled mean in §1. The centered finite-dimensional limit there is unchanged by the functional central limit theorem for the walk, followed by the central limit theorem over particles. Indeed at any finite list of positive times the limiting Gaussian marginals have no atom at zero.

For $t>0$ the chance that the sign indicator changes over $[t,t+ht]$ is $O(\sqrt h)$ uniformly in the integer shift. Conditional on the increments after time $t$ in this interval, the number of possible integer starting positions at time $t$ allowing a change is at most the range of those increments, as a change must straddle the edge from zero to one. The range has expectation $O(\sqrt{ht})$ by the martingale maximal inequality. Use the preceding atom bound at time $t$. This proves the time bracket estimate for the mesh argument on compact intervals after scaling. It also proves the same early-time estimate (9), since $p_t(0)\ge c/\sqrt t$ for $t$ bounded below by a positive constant, and a particle does not jump on $[0,eu_0]$ with probability at least $3/4$ for sufficiently small $u_0$. The finite samples have piecewise constant paths with finitely many jumps on each compact interval, so dense times with endpoints suffice. This proves the corrected (1) for Poissonized walks.

For leadership, apply the functional central limit theorem to $Y(\ell_N^2 v)/\ell_N$. At any fixed $v>0$ its distribution functions converge uniformly to the normal distribution function of variance $v$, so expectations of the comparison counts in §2 have the same limits, even with varying offsets. The maximal inequality bounds the movement probabilities there by $O(h/\epsilon^2)$ on intervals of rescaled length $h$, also giving the early-time bound with $c$ in place of $\epsilon$. The tag converges in law on compact intervals to Brownian motion, with continuous limit. Uniform convergence in probability of the rival quantile and the no-atom argument therefore give (2) for either strict or weak treatment of ties.

Finally the combined jump process has rate $N$ and the specified discrete jump chain. At either physical scale $t=t_0 u$ for fixed $u>0$, the Poisson counts at $(1\pm\eta)t$ straddle $\lfloor Nt\rfloor$ with probability tending to one for any fixed $0<\eta<1$, since $Nt\to\infty$. Monotonicity and continuity of the limiting curves give the same limits for the discrete dynamics upon sending $\eta$ to zero. Monotonicity again makes the convergence uniform in absolute error.

## 5. Joint logarithmic limits for the lattice walks

For the lattice models of §4 the following strengthening holds whenever $N,u\to\infty$ with no restriction on their relative rates:
$$
 \frac{-\log S_N(Nu)}{\log u}\longrightarrow\Theta(2z),
 \qquad
 \frac{-\log P_N(\ell_N^2u)}{\log u}
       \longrightarrow\Lambda(\Phi^{-1}(1-x)).                      \tag{4}
$$
Keep $\ell_N\to\infty$ for leadership. We work first in the independent Poisson clocks. The two fixed-ratio time comparisons in §4 have Chernoff error $O(\exp(-cNt_0u))$, so they will transfer (4) to the discrete dynamics.

Write $\lambda$ for the relevant limiting exponent and $Q(L)$ for the stationary limiting probability of survival on a logarithmic interval of length $L$ in [the main proof](../../p10c-rank-persistence.md). Thus $-L^{-1}\log Q(L)\to\lambda$.

**Lower survival bound.** Survival to $t_0$ has probability bounded away from zero by §4. On every subsequent block $[t,te^L]$ with $t\ge t_0$, the probability of satisfying the rank condition throughout that block alone is at least $Q(L)-o(1)$ as $N\to\infty$ for each fixed $L$, uniformly in $t$. For origin, apply the centered sign limit of §4 on $[1,e^L]$ with time scaled by $t$. The mean sign at every instant is nonnegative by the positive integer starts, so it suffices to meet the threshold with the centered sum. For leadership remove all deterministic gaps, decreasing the event, and use the same compact-interval quantile proof with rival offsets zero. These arguments apply to every sequence $t\ge t_0$, giving uniformity. As in §3 the events are positively associated on finite grids since the increments are independent. Passage to dense grids is valid for these piecewise constant paths. Multiplying the lower bounds for $\lceil\log u/L\rceil$ successive blocks and the initial interval, then sending $L\to\infty$, gives upper limit at most $\lambda$ in (4).

**Upper survival bound.** Fix $0<\epsilon<1$ and discard all constraints before $t_*=t_0u^\epsilon$. In the estimates below errors may be taken $O(u^{-A})$ with any prescribed fixed $A>\lambda+1$. We use the [strong approximation from §4 of the main proof](../../p10c-rank-persistence.md#4-transfer-of-the-powers-to-lattice-walks) on independent coordinate pairs.

If $N\le u$, then outside such an error every walk is within $C_A\log(t_0u)$ of its Brownian counterpart up to $t_0u$, by a union bound. In the origin problem increase every Brownian start by $2C_A\log(t_0u)$. The resulting Brownian success event on $[t_*,t_0u]$ contains walk success there. At $t_*$ the squared norm of the vector of starting offsets divided by $\sqrt{t_*}$ is $O((1+\log^2 u)/u^\epsilon)$ since $t_0=N\le u$. In leadership set the Brownian rivals' starts to zero and the tag's to $b\ell_N+3C_A\log(t_0u)$, again enlarging survival on the coupling event. The analogous squared norm is $O((1+\log^2 u)/u^\epsilon)$ using $t_0=\ell_N^2$ and $\ell_N\ge1$. The density and operator bound of §3 thus gives survival at most
$$
      O(1)u^{-(1-\epsilon)\lambda_N}+O(u^{-A}),
$$
where $\lambda_N$ is the corresponding finite-$N$ Brownian exponent, tending to $\lambda$.

For $N>u$ first consider origin. Fix $\eta>0$. At every deterministic time $t\in[t_*,Nu]$ compare the walk positive count $C_Y(t)$ to the count $C_B(t)$ of independent zero-start Brownian motions on the coupled space. For each particle, the sign-indicator difference has mean $O(t^{-1/2})$ by §4, and variance $O(\log N/\sqrt N)$ uniformly. Indeed $Nu\le N^2$, so the single-path coupling error is at most $C\log N$ except with probability $O(N^{-3})$, and a disagreement otherwise requires the Brownian value to lie within $C\log N+b$ of zero. Independence across particles, $N/\sqrt{t_*}=o(\sqrt N)$ and Bernstein's inequality give
$$
 \Pr\{|C_Y(t)-C_B(t)|>\eta\sqrt N\}
        \le 2\exp(-c_\eta\sqrt N/\log N)
$$
for sufficiently large $N,u$. Take a grid of spacing $N^{-4}$ including the endpoints of this interval. In each grid interval a Brownian path has probability $O(N^{-2}/\sqrt{t_*})$ of hitting zero by reflection and the starting density. The probability that more than $\eta\sqrt N$ of them do so is at most $\exp(-c_\eta\sqrt N)$ by the binomial tail. A union bound over $O(N^6)$ intervals and their endpoints costs $O(u^{-A})$ since $N>u$. Thus walk survival forces $C_B(t)\ge n-2\eta\sqrt N$ throughout the remaining interval outside this error. The Brownian comparison is stationary on the logarithmic clock, so the operator bound gives the preceding upper estimate with $\lambda_N$ replaced by $\beta_{\lfloor n-2\eta\sqrt N\rfloor}(N)$, tending to $\Theta(2z-4\eta)$. Weak positivity is covered by shifting integer starts as in §4.

For leadership with $N>u$, put $a_x=\Phi^{-1}(1-x)$. Except with probability $O(u^{-A})$, the $n$th largest rival is at least $(a_x-\eta)\sqrt t$ at every $t\in[t_*,t_0u]$. To verify this, use successive intervals $[v,(1+\delta)v]$ starting at $t_*$, with $\delta>0$ small and fixed. At their left endpoints the probability for each rival to exceed $(a_x-\eta/2)\sqrt v$ is uniformly at least $x+c_\eta$ for large $N,u$, by the central limit theorem and $b\ell_N/\sqrt v\le b u^{-\epsilon/2}$. Choose $\delta$ so that the threshold $(a_x-\eta)\sqrt t$ changes by at most $\eta\sqrt v/4$ on the interval and a single rival has probability below $c_\eta/2$ of moving more than $\eta\sqrt v/4$, by the maximal inequality. Thus the chance that fewer than $n$ rivals stay above the threshold is at most $\exp(-c'_\eta N)$ by independence and Hoeffding. Sum over $O_\delta(1+\log u)$ intervals. Couple just the tag with Brownian motion. The error $C_A\log(t_0u)$ is $o(\sqrt{t_*})$, so the tag's Brownian motion must stay above $(a_x-2\eta)\sqrt t$ there outside probability $O(u^{-A})$. This gives the same upper estimate with exponent $\Lambda(a_x-2\eta)$.

Finally $\Theta$ and $\Lambda$ are continuous at every finite level. On finite time grids Gaussian probabilities of staying above a common level are log-concave in the level by Prékopa's theorem. Passing to dense grids and using the no-atom property preserves log-concavity. The negative logarithms divided by the time horizon converge to the respective finite rates, which are therefore convex and continuous. Sending $\eta,\epsilon$ to zero yields lower limit at least $\lambda$ in (4) and finishes the proof.

## 6. Exact tails of both limiting curves

For the curves in (1) and (2) there are constants $C_S,C_P\in(0,\infty)$ such that
$$
 S(u)\sim C_S u^{-\Theta(2z)},\qquad
 P(u)\sim C_P u^{-\Lambda(a_x)},\qquad
 a_x=\Phi^{-1}(1-x),\qquad u\to\infty .
$$
Here the particle limit defining each curve has already been taken. For the lattice origin curve use the corresponding corrected starting height.

**A compact semigroup for the stationary limit.** Write $R(s)=\sum_j c_j e^{-j|s|/2}$ by the positive arcsine series, with $j$ running through the positive odd integers, $\sum_j c_j=1$ and $c_1=2/\pi$. Let $X_j$ be independent stationary standard Ornstein–Uhlenbeck coordinates of speeds $j$. Then $G(s)=\sum_j\sqrt{c_j}X_j(s)$ in law, using the continuous modification. Indeed the sum converges at each fixed time in $L^2$ and almost surely, and the continuous version follows from the covariance as in [the main proof](../../p10c-rank-persistence.md). Use two-sided stationary processes. Survival on any compact interval is determined up to null events by tests on a countable dense set with endpoints, since the minimum has no atom at the given level.

For either this product or one speed-one coordinate, use $\sigma$ for the stationary product Gaussian law. Kill when the observed linear combination fails to exceed the fixed level $a$. Let $K_t$ be the resulting semigroup on $L^2(\sigma)$, zero on starting points outside the half-space. To be precise, define $K_t f$ by conditioning the terminal value of $f$ times the survival indicator on the starting state. The product Markov property gives composition and stationary reversibility gives self-adjointness, by the dense-time description. All equalities are in $L^2(\sigma)$, so there is no need to specify a continuous observation for every exceptional starting state.

For each $t>0$ the free operator is Hilbert–Schmidt. Indeed in the product Hermite basis of finite multi-indices the sum of squared eigenvalues is $\prod_j(1-e^{-jt})^{-1}<\infty$. Its kernel is therefore in $L^2(\sigma\otimes\sigma)$ and so is the killed kernel by domination of the joint endpoint measures. Hence $K_t$ is compact. It is also nonnegative as a self-adjoint operator since $K_t=K_{t/2}^2$.

Let $r=\|K_1\|>0$ and $\Pi$ denote the top eigenprojection. The projection $\Pi 1$ is nonzero, since replacing a maximizing eigenvector by its absolute value cannot lower its Rayleigh quotient. For positive rational $t$ one has $K_t=K_1^t$ by uniqueness of the nonnegative operator root. The stationary rate $\lambda$ is therefore $-\log r$ by the large-integer asymptotic of $\langle 1,K_t1\rangle$. In particular $\lambda=\Theta(a)$ or $\Lambda(a)$ respectively, and for positive rational $t\to\infty$,
$$
             e^{\lambda t}K_t1\longrightarrow \Pi 1
                              \quad\text{in }L^2(\sigma).
$$
For scalar survival asymptotics it suffices to prove convergence at rational times, since we can bound any time between two rational times at vanishing distance and use monotonicity of unscaled survival.

**Origin.** At time zero keep the subprobability law of the whole state on survival for all $s\le0$ in (1), and translate its first coordinate by $\mu$. The resulting measure has density $f\in L^2(\sigma)$ since the original subprobability is dominated by $\sigma$, and the density of its translation is bounded by $\exp(\mu X_1-\mu^2/2)$ in state coordinates. Starting the free future from this translated state adds precisely $\sqrt{2/\pi}\,\mu e^{-s/2}$ to the observation. By conditional independence of future and past,
$$
                 S(e^T)=\langle f,K_T1\rangle
$$
with fixed level $2z$. The limit coefficient is $C_S=\langle f,\Pi1\rangle$, positive by (3).

**Leadership.** Now take the one-dimensional operators at $a_x$. For $s\ge0$ the quantile satisfies
$$
       a_x-b e^{-s/2}\le a_\nu(s)\le a_x
$$
by $0\le d\le b$. Fix a positive integer $m$ and write $\delta_m=b e^{-m/2}$. Let $f_m$ be the density relative to $\sigma$ of $X(m)+\delta_m$ with survival in (2) imposed up to time $m$. The process $X(s)+b e^{-s/2}$ on $s\ge0$ has the free transition law, and through time $m$ it must have stayed above $a_x$ on this event. Thus by reversibility
$$
 0\le f_m\le K_m f_b,\qquad f_b(y)=e^{by-b^2/2},\qquad
 \|f_m\|_2\le e^{-m\Lambda(a_x)}\|f_b\|_2 .
$$
For $T>m$ put $q=K_{T-m}1$. Continuing with the shifted process bounds future survival from above, and continuing with the unshifted process at the fixed threshold bounds it from below. Hence
$$
      \langle f_m,q(\cdot-\delta_m)\rangle
          \le P(e^T)\le \langle f_m,q\rangle .
$$
Write $h=\Pi1$. The function $q$ is nonnegative nondecreasing by coupling from different starting points, so $h$ also has a nonnegative nondecreasing version. Translation to $y-\delta_m$ preserves the above $L^2$ convergence for fixed $m$. Indeed the change of variables $x=y-\delta_m$ has bounded density ratio $e^{-\delta_m x-\delta_m^2/2}$ on the support $x\ge a_x$.

Thus along rational $T\to\infty$ the gap between the upper and lower limits of $e^{\Lambda(a_x)T}P(e^T)$ is at most
$$
 e^{m\Lambda(a_x)}\|f_m\|_2\,\|h-h(\cdot-\delta_m)\|_2
       \le \|f_b\|_2\,\|h-h(\cdot-\delta_m)\|_2\to0,
$$
by dominated convergence and almost everywhere continuity of the monotone version. Again (3) makes the resulting coefficient finite and strictly positive.
