# Gaussian stationary fluctuations with the lattice phase retained

We use the notation and estimates of the [stationary profile proof](PROOF.md). Assume $\lambda\uparrow1$ and $s=n(1-\lambda)\to\infty$. Set
$$
 t_i=(d^i-1)/(d-1),\qquad \gamma_n=\frac{\epsilon}{\lambda}\sum_{i\ge1}t_i q_i,
 \qquad Z=\sqrt{s}\left(W_1-\sum_{i\ge1}q_i\right).
$$
**Theorem.** $Z/\sqrt{\gamma_n}$ converges to a standard normal random variable. In particular along any subsequence with $\{\log_d(1/\epsilon)\}\to\theta$,
$$
 \gamma_n\longrightarrow
     \sum_{j\in\mathbb Z} x_j e^{-x_j},\qquad x_j=d^{j-\theta}/(d-1).
$$
The formula follows by shifting the index by $\lfloor\log_d(1/\epsilon)\rfloor$ and dominated convergence with geometric and double-exponential tails. In particular $\gamma_n$ stays bounded above and away from zero.

## 1. Fluctuations of finitely many short coordinates

We need $n v_i\to0$ for every fixed $i$. First, for each fixed $i,\delta>0$,
$$
                  \Pr(S_i<1-\delta)\le C e^{-cn}.
$$
Here are details. Run the chain from empty, dominated by the stationary version. At any fixed time $T$, the fraction at level $i$ is exponentially concentrated within any prescribed constant tolerance of its expectation. Indeed the number of potential updates is Poisson of mean $(1+\lambda)nT$, and the independent marks specify arrivals or potential services and their ranks. Changing one mark changes the sorted vector of lengths in $\ell^1$ by at most two, and later common updates are nonexpansive (sorting contracts $\ell^1$). The occupancy fraction thus changes by at most $2/n$. Condition on the update count and apply the bounded differences inequality. Conditional means for two counts differ by at most their difference divided by $n$, by appending marks. Poisson concentration gives the assertion.

For completeness the expectations from empty converge at each fixed time to the solution from zero of
$$
   \dot u_i=u_{i-1}^d-u_i^d-u_i+u_{i+1},\qquad u_0=1,\quad i\ge1.
$$
Indeed derivatives of expectations are uniformly bounded. Extract a coordinatewise locally uniform subsequence, apply concentration at each fixed time and pass to the integrated drift by dominated convergence. Uniqueness among $[0,1]$-valued solutions follows by the supremum norm Lipschitz bound and Gronwall. Monotonicity from empty makes $u_i$ nondecreasing in time. Its limiting vector is an equilibrium by the equation. At equilibrium $u_{i+1}-u_i^d=u_1-1$, which would force eventual negativity if $u_1<1$. Thus every coordinate tends to one. Choosing $T$ sufficiently large proves the exponential lower-tail bound.

Put $X_i=S_i-q_i$. For fixed $i$, (2) and the exponential estimate give $n\mathbb E X_i^2=O_d(d^i)$ and $n\mathbb E|X_i|^3\to0$, by first restricting to $|X_i|\le\delta$ then letting $\delta$ decrease. Along any subsequence extract further so that $(n\mathbb E X_i^2)^{1/2}\to z_i$ for all fixed $i$. Apply stationarity to $n X_i^2$. The quadratic jump contribution is $2b_i=o(1)$ and the Taylor remainders in the drift vanish by the third moment estimate and Hölder. Cauchy–Schwarz on the linear terms gives
$$
       (1+d)z_i\le d z_{i-1}+z_{i+1}.
$$
This is automatic if $z_i=0$. Since $z_0=0$ and $z_i\le C_d d^{i/2}$, all $z_i$ vanish. Otherwise a positive increment forces all subsequent increments to grow by factors at least $d$.

## 2. Weighted stationary identities

Take any smooth compactly supported test function $F$ and put $r=\sqrt{s}/n$, $A=\mathbb E[(S_1-\lambda)F(Z)]$. Let $G$ be a bounded primitive of $F$. Expanding $\mathbb E\mathcal L G(Z)=0$ for jumps of size $r$ at rates $n\lambda,nS_1$ gives
$$
         A/r=\tfrac12\mathbb E[(\lambda+S_1)F'(Z)]+O(r)
            =\mathbb E F'(Z)+o(1).
$$
Define $Y_i=\mathbb E[X_i F(Z)]$. We claim that for $L$ from (8),
$$
       Y_{i+1}=c_iY_i+A+R_i,\qquad
       \sum_{i=1}^{L-1}d^{-i}|R_i|=o(r).                              \tag{12}
$$
In fact let $P_i=\sum_{j=1}^i X_j$. Its drift is $\lambda-S_1+S_{i+1}-\lambda S_i^d$. Use stationarity on $P_i F(Z)$. Taylor expansion of $\lambda S_i^d$ about $q_i$ costs at most $C r_i$ in expectation. By (2),
$$
      \sum_{i<L}d^{-i}r_i=O_d(1/n+d^L/n^2)=o(r).
$$
The product of jump increments in the generator costs at most $C r[\lambda(1-\mathbb E S_i^d)+\mu_1-\mu_{i+1}]$, since only shorter queues change $P_i$. This is $O(r)$ and $o(r)$ for each fixed $i$. Finally
$$
 \frac{|\mathbb E[P_i\mathcal L F(Z)]|}{r}
      \le C\|P_i\|_2\big(n\sqrt{v_1}+\sqrt{s}\big).
$$
Indeed the drift of $Z$ is $\sqrt{s}(\lambda-S_1)$ and its quadratic jump rate is at most $2s/n$. The right side is bounded by $C d^{i/2}$ for $i<L$ by (2), since $d^L/n$ stays bounded, and tends to zero for fixed $i$ by §1. Weighted summation proves (12).

As $Y_1=A$, differentiating the deterministic recursion $q_{i+1}=\lambda q_i^d$ gives
$$
            Y_i=A\, t_i q_i/\lambda+o(r)d^i\qquad(1\le i\le L).
$$
Indeed the derivative obeys $q'_{i+1}=c_i q_i'+q_i^d$, so replacing the forcing by one costs at most $|A|d^i\sum_{j\ge1}d^{-j}(1-q_j^d)=o(r)d^i$ by dominated convergence. The remaining errors obey (12) and $c_j\le d$.

## 3. Passing to the total

For fixed $J\ge0$, summing up to $m+J$ from §3 of the profile proof and multiplying by $\sqrt{s}$ costs $o(1)$ in the last approximation, since $\sqrt{s}\,r d^m=O_d(1)$. The upper tail is negligible as $J\to\infty$. Indeed (8) and the error estimates following (11) give
$$
           \sqrt{s}\left[(L-m)a_L+\sum_{j=m+1}^{L-1}(j-m)e_j\right]=o(1),
$$
because $\sqrt{s/n}\to0$. The one-step inequality preceding (11) implies $\sqrt{s}a_{m+J}\le C_d2^{-J}+o(1)$ by iteration. Applying (11) starting at $m+J$ and then (8) bounds the remaining scaled sum of absolute errors by $C_d2^{-J}+o(1)$. The deterministic derivative tail vanishes by double-exponential decay. Thus
$$
                 \mathbb E[Z F(Z)]=\gamma_n\mathbb E F'(Z)+o(1).
$$
Tightness follows from (1). Along each convergent subsequence of $\gamma_n$ every weak limit satisfies the centered Gaussian integration-by-parts identity with this limiting variance. It uniquely identifies the Gaussian law, since multiplying the measure locally by the reciprocal Gaussian density gives a distribution with zero derivative. This proves the theorem.
