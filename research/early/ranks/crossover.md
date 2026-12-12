# Survival curves from deterministic starts

We use the Brownian rank problems and notation of [the main proof](ranks.md). Here the observation horizon and the particle count can grow together. The time scales below specify the dependence on the initial configuration in the scaling questions of [Ben-Naim and Krapivsky (2010), Eq. (18) and the discussion of Fig. 8](https://arxiv.org/abs/1009.0239). The last section treats their random sequential lattice dynamics on these scales.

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

For tightness, the probability a single sign changes in a subinterval of length $h$ in scaled time is $O_\delta(\sqrt h)$ by the bounded density at the subinterval start and the expected maximum displacement. The dyadic chaining argument in [the short-window proof, §3](rare.md#3-a-vanishing-fractional-gap) with $M=N$ gives a vanishing expected modulus for the normalized centered sums in the successive limits $N\to\infty$, mesh tending to zero. That argument only uses independence and the uniform per-path bound. Equivalently compare infima on finite grids to the full infimum, with the same error. Signs on a dense set with endpoints suffice as in [the main proof, §2](ranks.md#2-finite-intervals). The limiting minimum on a compact interval has no atoms by regression on the first Gaussian value, unchanged by adding a deterministic continuous function. The threshold is $(2n-N)/\sqrt N\to 2z$. This proves convergence of survival on $[\delta,u]$ in scaled time. Sending $\delta$ to zero and applying [the early-time estimate (9)](rare.md#5-joint-time-and-dimension-limits) proves (1).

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

For either problem let $t_0$ denote the crossover time $N$ or $\ell_N^2$. The chance of survival to $t_0$ is bounded below by a positive constant. Indeed for a sufficiently small fixed $v_0\in(0,1)$, the early-time estimates above give survival to $v_0t_0$ with probability at least $1/2$. On $[v_0t_0,t_0]$ remove all initial offsets, which makes the survival event smaller. This unshifted event is exactly stationary survival for time $\log(1/v_0)$ in the logarithmic clock, bounded below uniformly by [the transfer inequality](ranks.md#1-a-dimension-free-transfer) and boundedness of the exponents. The two events are positively associated. On finite time grids both are increasing in all independent Brownian increments, reversing the sign of rival increments in the leadership problem. Apply the product-measure correlation inequality and pass to dense grids, since boundary contacts are crossed immediately as in the main proof. The same argument for $[0,t_0]$ and $[t_0,t_0u]$ gives the lower bounds of (3).

For the upper bounds discard survival before $t_0$. In the origin problem the density of the positions at $t_0$ divided by $\sqrt{t_0}$ relative to standard Gaussian measure has $L^2$ norm $\exp(\sum_i x_{i,N}^2/(2N))\le e^{b^2/2}$. In leadership, improve the tag's position by putting all initial rivals at $-b\ell_N$ and translating all initial positions by $b\ell_N$. Only the tag is then shifted from zero, so the same $L^2$ bound holds. Apply Cauchy–Schwarz and the killed semigroup operator norm $e^{-\lambda\log u}$ from [the main proof, §1](ranks.md#1-a-dimension-free-transfer). This proves (3).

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
