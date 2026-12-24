# Endpoint laws for positivity of Gaussian moving averages

Let $g$ be strictly positive and smooth on the line, with $|g(x)|+|g'(x)|\le C e^{-a|x|}$ for some $a>0$. For white noise $W$ on $[0,T]$ set
$$
 X_T(t)=\int_0^T g(s-t)\,dW(s),\qquad 0\le t\le T .
$$
For $T\ge2$, fixed $M\ge0$ and $0<\eta<a$ condition on
$$
 A_T(M)=\{ X_T(t)\ge -M e^{-\eta\min(t,T-t)}\text{ throughout}\}.
$$
Write $Z_T=\Pr(A_T(0))$. We will prove the following.

1. Under this conditioning, the noises viewed from the two ends converge locally and jointly to **independent** half-line laws.
2. $\Pr(A_T(M))/Z_T$ tends to a finite positive limit.
3. For the stationary convolution $X$ using all of $\mathbb R$, let $b$ be its exponential persistence rate at zero. Then
$$
          Z_T\sim c e^{-bT},\qquad
          \Pr(\min_{[0,T]}X\ge0)\sim c' e^{-bT}
$$
with strictly positive finite constants. The rate exists by Gaussian association and subadditivity. It is finite by positive probability on unit intervals, and positive by sampling at sufficiently large fixed spacing. Indeed the sampled covariance after normalization has all eigenvalues in $[1-\epsilon,1+\epsilon]$ by summability at that spacing, giving orthant probability at most $(\sqrt{(1+\epsilon)/(1-\epsilon)}/2)^n$ by density comparison.

Local convergence of white noises means weak convergence of their primitives uniformly on compact sets, with reversal at the right using the primitive $W([T-t,T])$. We can include any finite number of fixed compactly supported $L^2$ tests.

> **Note on the hypotheses (verification campaign, 2026-12):** The proof below uses smoothness of $g$ only through the bound on $g'$: in the residual-supremum bound of §1 and in (4), where $t\mapsto g(\cdot-t)$ is differentiated into $L^2$ and the fundamental theorem of calculus is applied. Both steps hold verbatim if $g$ is only absolutely continuous (for example Lipschitz with a kink) and $|g(x)|+|g'(x)|\le Ce^{-a|x|}$ holds for almost every $x$. In that case $t\mapsto g(\cdot-t)$ is still $C^1$ into $L^2$ with derivative $-g'(\cdot-t)$. Positivity is used in two ways. Association and the monotonicity of positive translations need $g\ge0$ everywhere. The local translations need $\min_{[-2,2]}g>0$, and §2 and §4 use positivity of $g$ on compact intervals. Strict positivity on the whole line, as assumed, covers both. The parameters must satisfy $a>0$ and $0<\eta<a$, and §3 adds $c>\eta$. See the [review report](../../review/reports/r031.md).

## 1. Uniform bounds

We condition above any continuous nonpositive barrier $h$. On each interval of length at most one the probability of exceeding 1 is bounded below uniformly. A unit-length piece of noise within distance two gives a scalar Gaussian direction with coefficients bounded below on this interval. The residual supremum has bounded mean by the variance and derivative bounds. This also excludes atoms for the minimum relative to a continuous barrier. Gaussian association applies because every pair of outputs has nonnegative covariance.

Here is a local moment estimate using only translations and association. For deterministic $f$ put $N(f)=\sum_j\|f\|_{L^2[j,j+1]}$ over unit blocks, extending by zero as necessary. Let $D_T$ be the supremum of $\log\mathbf E_A e^{W(f)}$ over tests $f$ supported in one such block with norm at most one, and events $A$ testing the barrier on an arbitrary subset of times (finite sets suffice). The subscript denotes conditioning. Allow thresholds up to 1. This supremum is finite for fixed $T$, by association and a uniform positive probability for exceeding 1 on each block. By Hölder, for $N(q)\le1$,
$$
                     \log\mathbf E_A e^{W(q)}\le N(q)D_T.            \tag{1}
$$

To bound the moment for $\lambda f$, translate the noise by $\lambda f$ and discard tests within distance $l\ge1$ of its block. If $A'$ denotes the remaining unshifted event, $\Pr(A')/\Pr(A)\le e^{C(1+l)}$ by association. On the remaining times the upward shift is at most $C|\lambda|e^{-a\,\mathrm{dist}}$ where distance is to that block. It is dominated by the shift produced by a nonnegative $q$ of $N(q)\le C'|\lambda| e^{-al}$. Indeed on each remaining unit interval use a constant on a unit piece of noise within distance two to dominate its supremum, using the strictly positive minimum of $g$ on $[-2,2]$, and sum the resulting geometric series. Taking $l=C_0+a^{-1}\log(1+|\lambda|)$ makes $N(q)\le1/2$. Consequently
$$
 \log\mathbf E_A e^{\lambda W(f)}
 \le \lambda^2/2+C(1+l)+\log\mathbf E_{A'}e^{W(q)}
 \le \lambda^2/2+C(1+l)+D_T/2 .
$$
Here the Cameron–Martin formula for the $q$ translation also has a term $-\|q\|_2^2/2$ which we dropped. At $\lambda=1$ this bounds $D_T$ by an absolute constant for the given kernel. For arbitrary $\lambda$ we obtain Gaussian tail bounds by Chernoff.

In particular the conditional first moment of $|W(f)|$ is at most $C N(f)$ for general $f$ by splitting it across blocks. Raising thresholds on a unit interval by $\epsilon\le1$ from a nonpositive barrier costs at most $C\epsilon$ in log probability. Indeed a positive local translation $q$ of $N(q)\le C\epsilon$ carries the original event into the raised event. The probability ratio is at least $\mathbf E_A \exp(-W(q)-\|q\|_2^2/2)\ge e^{-C'\epsilon}$ by Jensen. Thus the conditional probability of coming within $\epsilon$ of the barrier anywhere on that block is $O(\epsilon)$. Subdividing changes into steps of at most one shows that changing between any two nonpositive barriers costs in log probability at most $C$ times the sum over unit blocks of the supremum of the absolute changes. Pass from finite tests to continuous monitoring by dense grids. In particular
$$
                  1\le\Pr(A_T(M))/Z_T\le e^{C_\eta M}.             \tag{2}
$$

The single-block Gaussian tail estimate and Minkowski give for all $p\ge2$,
$$
                 \|W(f)\|_{L^p(\Pr_A)}\le C\sqrt p N(f).             \tag{3}
$$
This extends to independent extra noise or a bounded product of conditioned systems with constants adjusted. Grids of unit blocks may be translated or reflected at bounded cost.


In particular the primitives are tight on compact sets by the increment moments, and fixed $L^2$ tests of bounded support follow by approximation. For a differentiable family of kernels $f_t$ on a compact unit time block, all conditional $L^p$ norms of the supremum of $|W(f_t)|$ are bounded by
$$
        C\sqrt p\left(N(f_{t_0})+\int N(\partial_t f_t)\,dt\right),\quad p\ge2,
                                                                    \tag{4}
$$
by the fundamental theorem of calculus and Minkowski. This gives Gaussian tails at the indicated scale. For moving averages, truncating noise beyond distance $l$ from a fixed block incurs $O(e^{-al})$ in this bound. Hence in any endpoint limit the convolutions converge locally jointly with the noise, and the margin bounds pass to the limit by open sets.

## 2. Resampling and uniqueness

Take a joint subsequential limit of the two ends. On the left write $Y(t)$ for the convolution of the half-line noise, $h(t)=-M e^{-\eta t}$ for its barrier. For any integer $k\ge2$ write $Y=L+R$ using the noise on $[0,k]$ and $(k,\infty)$ respectively. Given the right portion $(k,\infty)$ of this half-line and also the entire opposite end, the law of the prefix is ordinary white noise $\gamma_k$ restricted and normalized on
$$
                 S(R)=\{L+R\ge h\text{ on }[0,\infty)\}.            \tag{5}
$$
This holds also with the opposite end unobserved, and with left and right interchanged and $g$ reflected.

Indeed at finite $T$ propose an independent ordinary prefix and accept if the new path survives throughout. The joint measure of the original and proposed noise on acceptance is symmetric under interchanging their prefixes. This identity passes to the limit. On $[0,J]$ the candidate minimum relative to the barrier has no atom at zero by a positive direction of the fresh prefix. On unit intervals starting at $j>J>k$ the change has expected supremum $O(e^{-a(j-k)})$ by (4). A rejection there costs $O(e^{-a(j-k)/2})$ by the margin bound and Markov's inequality, both in the limit and before taking it. This proves the symmetry for bounded continuous local tests and hence as measures. On disintegrating with respect to the unchanged noise the identity is
$$
                 \nu(dx)\mathbf1_{S(R)}(y)\gamma_k(dy)
                 =\nu(dy)\mathbf1_{S(R)}(x)\gamma_k(dx).
$$
Here $\nu$ is the conditional prefix law and is supported on $S(R)$. Almost surely $\gamma_k(S(R))>0$. Indeed beyond some random finite point $R(t)-h(t)\ge e^{-a(t-k)/2}$ by the summable margin estimates and (4) for the original prefix. A fresh prefix exceeds the negative of that envelope throughout a sufficiently far tail with probability at least $3/4$ by (4). On the remaining compact interval its absolute supremum is bounded with probability at least $3/4$ for a sufficiently large bound. Add a large positive deterministic constant to that prefix noise, which translates its law to an equivalent law and increases the path everywhere, uniformly on the compact interval. This proves positivity and (5).

Here is a uniform overlap argument. For every $\epsilon>0$ the suffix has probability at least $1-\epsilon$ of satisfying, for fixed large $D,J$ independent of $k$,
$$
 \begin{aligned}
 |R(t)|&\le D e^{-a(k-t)/2} &&(0\le t\le k),\\
 R(t)-h(t)&\ge-D &&(k\le t\le k+J),\\
 R(t)-h(t)&\ge e^{-a(t-k)/2} &&(t\ge k+J).
 \end{aligned}
$$
This follows by (4) and the preceding tail argument, choosing $J$ first. For such suffixes, $\gamma_k(S(R))$ is at most $C_D$ times $p_k=\gamma_k\{L\ge h\text{ on }[0,k]\}$ by the barrier comparison in §1 with the barrier lowered by the first envelope.

There is a common subset of every one of these admissible prefix sets of $\gamma_k$-mass at least $c_{D,J}p_k$. Start by imposing $L\ge h$ up to $k$. Under this law (4) still applies beyond $k$, so with probability at least $3/4$ we have $L(t)\ge-e^{-a(t-k)/2}$ for $t\ge k+J$ (increase $J$ in advance if necessary), and with probability at least $3/4$ we have $L$ bounded below by a uniform constant on $[k,k+J]$. Translate the prefix by
$$
                         f(s)=C_{D,J}'e^{-a(k-s)/2}.
$$
By strict positivity of $g$ on compact intervals this adds at least the first envelope on $[0,k]$ and enough on $[k,k+J]$ to meet all the tests. Both $N(f)$ and $\|f\|_2$ are bounded independently of $k$. Restrict further to $|W(f)|$ bounded with conditional probability at least $3/4$ by (3). The Gaussian translation formula on this subset gives the claimed lower bound. Thus all these conditional prefix laws dominate a single probability measure times a positive constant independent of $k$.

Any mixture of two possible left limits satisfies (5) with the same conditional kernel, and the same bounds. Its tail sigma field is trivial. Indeed if a tail event and its complement both have positive probability, choose $\epsilon$ less than half the smaller probability. Conditional on either event the prefix law then still contains at least half the common component just obtained, at every $k$. This precludes separation in total variation, whereas approximating the event by prefix events via martingale convergence gives separation tending to one. The argument works for the intersection of the completed suffix sigma fields.

The density of either left limit relative to their equal mixture is measurable with respect to each completed suffix field by (5), hence constant. This gives uniqueness. Likewise conditioning the left limit on any event of positive probability at the opposite end preserves (5), so its density relative to the original left limit is constant. Thus the limits are independent.

For later use the limiting noise on any fixed finite prefix is absolutely continuous relative to ordinary noise by (5). Furthermore, for a compact interval of times the minimum of the limiting convolution relative to any continuous threshold has no atoms. Indeed given the suffix, ordinary prefix noise has a direction positive throughout that time interval. The same applies to a finite product of independent ends for any Gaussian test family with a well-defined continuous suffix contribution under the limiting laws and with a common strictly positive direction in a finite prefix, by conditioning on the suffixes.

Finally under $A_T(M)$, testing the zero barrier at distance at least $J$ from both ends costs at most $O_M(e^{-\eta J})$ in failure probability by §1. On the two remaining compact intervals the test probability converges by endpoint convergence and absence of boundary atoms. Thus $\Pr(A_T(0)\mid A_T(M))$ converges, and (2) bounds the limit away from zero.

## 3. Comparing events with the same interior

Take a fixed finite collection of independent systems as above, all of length $T$ with possibly different kernels, and allow additional independent noise. Let $A(M)$ be the intersection of their $A_T(M)$ and $Z=\Pr(A(0))$. Consider an event $B$ of nonnegativity of continuous centered Gaussian linear tests of these noises. The following conditions suffice for $\Pr(B)/Z$ to converge to a finite strictly positive limit.

* There is one output per system on $[0,T]$, with optional additional compact tests at the ends. On each unit block at distance $l$ from the nearer endpoint, the difference between the output and the corresponding $X_T$ satisfies (4) with parenthesis $O(e^{-c l})$ for some $c>\eta$. We can also use this supremum bound directly. Constants are uniform under conditioning on $A(M)$ for any $M\ge0$.
* Under $A(M)$ the target outputs on every fixed length from the ends, including the additional tests, converge jointly as continuous functions for each fixed $M$. The limit of each such compact minimum has no atom at zero.
* For every fixed length $J$ there is a deterministic Gaussian translation of bounded $N$ (uniformly in $T$, allowed to depend on $J$) which increases all reference and target outputs weakly and the target outputs on those compact end pieces by at least one, including the additional tests.

Indeed under $A(M)$ the requirements of $B$ at distance at least $J$ fail with probability tending to zero uniformly in $T$ as $J\to\infty$ for fixed $M$. Sum the margin bound at scale $M e^{-\eta l}+e^{-c l/2}$ and use (4) for the differences. Thus $\Pr(B\mid A(M))$ converges. For $M=0$ it has positive lower limit. Choose $J$ so the middle tests hold with conditional probability at least $3/4$. The end outputs are bounded below by a fixed constant with probability at least $3/4$ by tightness. A fixed multiple of the translation enforces all the tests while retaining $A(0)$, at bounded relative cost as in §2 by (3).

It remains to pass from the intersection to $B$ alone. For integer $m\ge1$,
$$
 \frac{\Pr(B\cap(A(m+1)\setminus A(m)))}{Z}
       \le C e^{C(m+1)}\sum_{l\ge0}\exp(-c_1m^2 e^{2(c-\eta)l}).
$$
Indeed use (2), then under $A(m+1)$ failure of $A(m)$ on $B$ requires a discrepancy at least $m e^{-\eta(l+1)}$ on some block. The bound is summable in $m$. The events $A(m)$ exhaust the space for each finite $T$, and each intersection ratio has a limit by §2 and the compact comparison just proved. This proves the assertion.

## 4. Joining intervals

First apply §3 with one system and target the stationary process, adding independent white noise outside $[0,T]$. The missing tails satisfy (4) with exponential decay, and the end limits are the half-line laws completed with independent outside noise, by truncation. For the second application use two adjacent intervals of length $T$ with independent reference systems and target the single convolution on their union. On either interval the difference comes from the other interval and again decays exponentially with distance from the join. The compact limits use the two independent inner ends at the join and the two independent outer ends at the extremes. In both applications compact minima are atomless by §2, and positive translations on unit pieces just inside the ends meet the third condition by strict positivity of $g$.

Thus $\Pr(\min X\ge0\text{ on }[0,T])/Z_T$ and $Z_{2T}/Z_T^2$ have positive finite limits. In particular $f(T)=\log Z_T+bT=o(T)$ and $f(2T)-2f(T)\to D$ for a finite constant $D$. Iterating the identity and using $2^{-j}f(2^j T)\to0$ gives
$$
 f(T)=-\sum_{j\ge0}2^{-j-1}(f(2^{j+1}T)-2f(2^jT))\longrightarrow-D .
$$
This proves assertion 3.

See the [finite polynomial application](PROOF.md) and [source comparison](PRIOR.md).
