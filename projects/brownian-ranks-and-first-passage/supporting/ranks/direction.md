# A uniform survival formula from nonnegative starting points

Let the independent coordinates be $x_i+\sigma_i B_i(t)$ with standard Brownian motions, $\sigma_i>0$ and $x_i\ge0$, at least one positive. Write $\tau$ for first entry into the closed negative orthant. Put
$$
 y_i=x_i/\sigma_i,\qquad W=\sum_i y_i,\qquad a_i=y_i/W,
 \qquad R(z)=\prod_i 2\Phi(-z_i).
$$
Here $\Phi$ is the standard normal distribution function. With $\beta=\beta_1(N)$ the exact exponent of the [orthant theorem](../../p10d-orthant-hitting.md), uniformly over all these starting points and every real $T$,
$$
 \boxed{\displaystyle
 \Pr(\tau>W^2 e^T)=\exp\left(-\beta H_a(T)\right)(1+o(\beta)),\qquad
 H_a(T)=\int_{-\infty}^T R(a e^{-s/2})\,ds.}                       \tag{1}
$$
All errors refer to $N\to\infty$. Since $1-R(z)\le C\|z\|_1$ and $R(z)\le e^{-c\|z\|_1}$ for $z\ge0$, we have $H_a(T)=\log(1+e^T)+O(1)$ uniformly, so in particular survival to time $t$ is $(1+t/W^2)^{-\beta}(1+O(\beta))$. The estimates for $R$ follow from the bounded density and the Gaussian upper tail bound.

At physical time $W^2e^s$ divide each standardized coordinate by $W e^{s/2}$. The resulting process is stationary standard Ornstein–Uhlenbeck noise of correlation $e^{-|u|/2}$ plus $a e^{-s/2}$. From any deterministic logarithmic time $s$ onward it follows the ordinary OU dynamics with initial density
$$
 g_z(G)=\exp(z\cdot G-|z|^2/2),\qquad z=a e^{-s/2}
$$
relative to standard Gaussian measure. We first prove (1) on intervals bounded above, then extend it using the killed semigroup.

## 1. Early times

The chance of failure in a log-time cell $[s,s+N^{-2}]$ is at most
$$
 C2^{-N}\exp(-c e^{-s/2}).
$$
Indeed, by reflection and independence, the chance that every coordinate becomes nonpositive somewhere in the cell, possibly at different times, is the product over $i$ of
$$
 F(a_i e^{-s/2}),\qquad F(u)=\mathbf E\Phi(-u+\rho|G_1|),\quad
 \rho^2=e^{1/N^2}-1 .
$$
For $u\ge0$, $F(u)\le(1/2+C/N)e^{-cu}$ for absolute constants and large $N$. At zero use the bounded density, on $[0,2]$ use $-F'\ge c_0>0$ by restricting to $|G_1|\le1$, and above two use $F(u)\le2\Phi(-u/\sqrt{1+\rho^2})$. Summing cells backwards and using $\beta\asymp N^2 2^{-N}$ shows that the chance of any failure before $-M$ is $o_M(1)\beta$ as $M\to\infty$, uniformly for large $N$. The corresponding tail of $H_a$ is uniformly $o_M(1)$ as well.

Fix a compact interval of log times. For a window starting at $s$ there of length $\delta\le1$ with $\delta>0$ fixed, its unconditional hitting probability is
$$
 R(z) P_N(\delta)+O(\beta\delta^{3/2}),\qquad z=a e^{-s/2},                    \tag{2}
$$
where $P_N$ is the stationary hitting probability. To verify this, work with the stationary paths, multiplying the hitting indicator by $g_z$ at the initial time. Replace the single-coordinate factors $g_{z_i}(G_i)$ one at a time by $R_i=2\Phi(-z_i)$. Conditional on the other paths, the difference vanishes if those coordinates never simultaneously become nonpositive. Otherwise the hit indicator agrees with $1_{G_i\le0}$ unless coordinate $i$ reaches zero in the window. Against $1_{G_i\le0}$ the replacement is exact. The error given the other paths is at most
$$
 \mathbf E\left[|g_{z_i}(G_i)-R_i|1_{\{i\text{ reaches zero}\}}\right]
 \le C z_i\sqrt\delta,
$$
with constants here allowed to depend on the compact interval. Indeed $|g_{z_i}(u)-R_i|\le C z_i(1+|u|)e^{C|u|}$, and the conditional crossing probability given $G_i=u$ is $2\Phi(-|u|/\sqrt{e^\delta-1})$. Integration proves the bound. The remaining tilted coordinates start with nonnegative shifts, so their joint event with the untilted ones has probability at most the stationary $(N-1)$-coordinate hit probability $O(\delta\beta)$ by [the stationary estimate (7)](../../p10d-orthant-hitting.md#4-separating-windows), for sufficiently large $N$ depending on $\delta$. All factors already replaced are at most one. Sum over $i$ using $\sum z_i=e^{-s/2}$ to prove (2).

For a fixed compact interval $[u,v]$, partition it into equal windows of length $\delta$. The error in the union bound is at most that for the stationary process by coupling, since the number of hit windows minus one, truncated below at zero, is monotone. For each fixed partition that stationary error is $o(\beta)$ by the same stationary estimate. Summing (2), dividing by $\beta$, and letting first $N\to\infty$ then $\delta\downarrow0$ gives
$$
 \Pr(\text{hit on }[u,v])=\beta\int_u^v R(a e^{-s/2})\,ds+o(\beta),
$$
since the accumulated normalized error is $O_{u,v}(\sqrt\delta)$ and the integrand is uniformly Lipschitz on this interval. The estimate is uniform in the right endpoint by monotonicity and a finite mesh. Together with the early tail bound this proves (1) uniformly for $T$ below any fixed upper bound.

## 2. Arbitrarily late times

Use Gaussian inner products, $K_t$ for the killed OU semigroup extended by zero, $P_t$ for the free semigroup, and $Q(t)=\langle 1,K_t1\rangle$. We have
$$
 Q(t)=e^{-\beta t}(1+o(\beta)),\qquad
 \|K_t1-Q(t)\|_2=o(\sqrt\beta)e^{-\beta t},                         \tag{3}
$$
uniformly for $t\ge0$. Indeed let $f$ be the positive unit principal eigenfunction and $d=1-\langle 1,f\rangle^2$. The remaining eigenvalues at time one are at most $e^{-1/2}$ by the Gaussian Poincaré inequality and the variational principle for the Dirichlet form restricted to the surviving region. Alternatively, in the span of any two killed eigenfunctions take a nonzero combination of Gaussian mean zero, extend by zero, and apply the free Gaussian Poincaré inequality. Thus $Q(1)\le (1-d)e^{-\beta}+de^{-1/2}$. But the stationary fixed-window estimate gives $Q(1)=1-\beta+o(\beta)$, whence $d=o(\beta)$. The principal projection and contraction at rate $\beta$ on the complement give (3), with the convention $K_0 1$ is the surviving-region indicator.

For $z\ge0$, $A=\sum z_i\le1$, let
$$
 D(z,t)=\langle g_z-1,K_t1\rangle .
$$
We claim $|D(z,t)|\le C A\beta e^{-\beta t}$. For an event $E$ that the stationary process hits during any initial window of length at most one,
$$
 \mathbf E[(g_z(G)-1)^2 1_E]\le C A^2\beta.                         \tag{4}
$$
Indeed $|\log g_z|\le\sum z_i(|G_i|+1/2)$ and convexity gives $|g_z-1|^2\le A^2\sum_i (z_i/A)(e^{|G_i|+1/2}-1)^2$ for $A>0$. Drop coordinate $i$ from the hitting event and use independence and the stationary $(N-1)$-coordinate hit bound $O(\beta)$. This proves (4). For $0\le t\le1$ it implies the claim by Cauchy–Schwarz and $\Pr(E)=O(\beta)$. For $t>1$,
$$
 D(z,t)=D(ze^{-1/2},t-1)-\langle g_z-1,(P_1-K_1)K_{t-1}1\rangle.
$$
This uses the free Gaussian transition. In the last term take $E$ to be a hit up to time one. The constant $Q(t-1)$ in the future factor costs $O(A\beta)e^{-\beta(t-1)}$ by (4). For the centered part use Cauchy–Schwarz, (4), stationarity and (3), with the same bound. Iterating gives the claim since $e^{\beta-1/2}$ is bounded away from one.

Finally fix a large $U>0$. For $T>U$, put $t=T-U$, $z=a e^{-U/2}$. Write $E_U$ for failure by $U$ on the shifted trajectory and $Y_U$ for its value at $U$. The Markov property gives survival to $T$ as
$$
 Q(t)+D(z,t)-\mathbf E[1_{E_U} K_t1(Y_U)] .
$$
The defective endpoint law $\Pr(E_U,Y_U\in dx)$ has Gaussian density $g_z(x)p(x)$, where $p$ is the conditional probability of $E_U$ given $Y_U$. Its squared $L^2$ norm is at most $\mathbf E[1_{E_U}g_z(Y_U)]=O_U(\beta)$. Indeed $g_z(Y_U)$ is increasing in the coordinates and the event $E_U$ is decreasing. Gaussian association, since the path covariances are nonnegative, bounds the expectation by $\Pr(E_U)\mathbf E g_z(Y_U)=\Pr(E_U)e^{|z|^2}$. Equivalently, tilting by this normalized endpoint exponential only adds nonnegative shifts to the entire past. By §1, $\Pr(E_U)=\beta H_a(U)+o_U(\beta)$ at fixed $U$.

Consequently (3) and Cauchy–Schwarz replace the last expectation by $Q(t)\Pr(E_U)+o_U(\beta)e^{-\beta t}$. We obtain survival
$$
 e^{-\beta t}\left(1-\beta H_a(U)+O(\beta e^{-U/2})+o_U(\beta)\right).
$$
Since $H_a(T)=H_a(U)+t+O(e^{-U/2})$ uniformly for $T>U$, letting $N$ and then $U$ tend to infinity proves (1). Here $o_U(\beta)$ denotes a remainder for fixed $U$.
