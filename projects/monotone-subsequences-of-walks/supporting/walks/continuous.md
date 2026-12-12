# A continuous lower bound

For independent centered Gaussian, symmetric Laplace or centered uniform increments of positive variance, the longest increasing subsequence satisfies
$$
 \mathbf P\left\{L_n\ge c\sqrt n
    \left(\frac{\log n}{\log\log n}\right)^{3/4}\right\}\ge p
 \tag{1}
$$
for absolute $c,p>0$ and all large $n$. The same proof works with constants depending on the law for centered, compactly supported increments with a bounded density. We use [the forest construction](forest.md). Normalize the variance to one by rescaling.

## 1. Spreading the terminal allocations

Use the construction at initial width $w$ a large power of two, with $M=t^{3/2}\asymp(\log w/\log\log w)^{3/2}$ as in §4 of the forest construction. We need the selected up-steps of the simple walk to use each starting level at most $2M$ times. Taking all roots of each terminal subproblem could violate this condition because a terminal subproblem may have width much greater than one.

Instead, keep only terminal subproblems of density at least $\delta M$ for a small fixed $\delta>0$. The expected sum of their root counts remains at least $cMw$, since the others contribute at most $\delta Mw$ and the expected original sum is $\gtrsim Mw$. In each retained problem of width $a$ and root count $m'\ge\delta Ma$ there is still a fresh forest conditionally on the splitting data. At each depth allocate the first $b=\lfloor\delta M/4\rfloor$ active roots, or all if fewer, and continue with descendants of the remaining suffix. The number of active roots starts at $m'$ and decreases by the allocated count plus a martingale difference at each step. The martingale has final second moment at most $2am'$ since the expected active count never exceeds $m'$ and offspring variance is two. Thus the probability that the absolute martingale ever exceeds $m'/2$ is at most $8a/m'$. Off this event all $a$ allocations are full. The expected number selected is therefore $\gtrsim m'$ since $m'\le2Ma$. This modification respects the same concatenation order.

Consequently, using the return time truncation of §5 of the forest construction, we can select up-steps of the first $N=\lceil Cw^2\rceil$ steps of a simple symmetric walk with starting levels weakly increasing, at most $2M$ per level, total at most $2Mw$ and expected total at least $cMw$. Indeed discard the output if the excursions do not finish in time, taking $C$ large. This selection uses only the step signs and any independent auxiliary randomness.

## 2. Coupling to the sampled process

Let $B$ be standard Brownian motion. For $r\ge1$ put $\tau_0=0$ and let $\tau_{j+1}$ be the first time after $\tau_j$ that $B$ moves distance $r$ from $B(\tau_j)$. The signs of these moves are independent fair coins. The process $B(\tau_j)/r$ is our simple walk.

Use one of these observation schemes $0=T_0<T_1<\cdots$ on the same Brownian path.

* For Gaussian increments put $T_i=i$.
* For Laplace increments use an independent rate-one Poisson process of observation times. Mixing a centered normal of variance $t$ over exponential $t$ gives characteristic function $(1+u^2/2)^{-1}$.
* For a centered compactly supported density write $\mu_\pm(da)=\mathbf P(\pm X_1\in da)$ on $a>0$, and $m_+=\mathbf E(X_1)_+$. At each observation draw a fresh pair $(a,b)$ with law $(a+b)\mu_+(da)\mu_-(db)/m_+$ independently of the Brownian path. Observe next at the first exit from $(-b,a)$ relative to the observed position. The probability of exiting through $a$ is $b/(a+b)$, so integrating gives exactly the required law at both ends.

In each case $B(T_i)$ is the required walk, and the observation gaps are iid of mean one and finite second moment. For the last case the mean follows by optional stopping for $B_t^2-t$, since the displacement has variance one. The gap is bounded by the exit time from a fixed bounded interval, whose tail is exponentially bounded by the Markov property.

## 3. Hitting a small target during one crossing

Fix a sufficiently small constant $\epsilon>0$. Given the past at the start of a crossing, put its starting height at zero and consider any interval $J\subset[\epsilon r,2\epsilon r]$ of length comparable to $1/r$ with fixed positive comparison constants. Uniformly for all large $r$, the conditional probability of observing a point in $J$ strictly before the next crossing endpoint and exiting upwards is bounded below by a positive constant.

Here is a proof including the observation phase. Wait for the first observation strictly after the crossing start. With probability bounded below, the path up to that observation stays within distance $C_0$ of zero for an absolute constant (law-dependent in the compact case). For Gaussian sampling the residual time is at most one. For Poisson sampling it is a fresh exponential by independence and memorylessness. For bounded exit distances the path until the next observation stays within twice their common bound. Use the filtration revealing each new pair only at its observation. After this first observation the future is fresh, including the next pair if applicable. Work from its value $z$ with $|z|\le C_0$.

For sums of $k$ new increments let $f_k$ be the density. We use
$$
 \|f_k\|_\infty\ll k^{-1/2},\qquad
 f_k(x)\gtrsim k^{-1/2}\quad(|x|\le3\sqrt k,\ k\text{ large}).
$$
Indeed the characteristic function belongs to $L^2$ by the bounded density, is strictly below one in modulus off zero and tends to zero at infinity. Its $k$th power under scaling $u/\sqrt k$ converges in $L^1(du)$ to $e^{-u^2/2}$ by the quadratic expansion at zero and geometric decay outside a neighborhood of zero using the $L^2$ bound. Fourier inversion proves the estimates, with finite small $k$ included for the upper estimate by convolution.

For $\epsilon^2r^2\le k\le2\epsilon^2r^2$ the chance that the $k$th new sample is in $J$ is at least $c|J|/\sqrt k$. We can require that the Brownian path has stayed in $(-r,r)$ up to that sample. To see this, first bound the probability of both landing in $J$ and having an earlier sample outside $[-r/2,r/2]$. If that sample belongs to the first half, the maximal inequality for partial sums and the density bound for the remaining half give $C(k/r^2)|J|/\sqrt k$. For the second half reverse the order of the increments. Since the final position lies in $J$, a reversed partial sum must then exceed $r/4$ in absolute value, and the same bound follows using the first half for the density. Finally the probability of any Brownian displacement within a sampling gap exceeding $r/3$ from its initial point among these $k$ gaps is $O(k e^{-c'r})$. This is zero for large $r$ with bounded exit distances, and follows by reflection for unit gaps or by first excluding gaps longer than $r$ in the exponential case. Thus choosing $\epsilon$ sufficiently small and then $r$ large leaves probability at least $c'|J|/\sqrt k$.

Count samples in $J$ before exit in this range of $k$. Their expected count is bounded below by a positive constant, and the second moment is bounded above by a constant. For the latter, ignore the exit restriction and use the density bounds for pairs $k<l$ to obtain at most $C|J|^2/(\sqrt{k}\sqrt{l-k})$ per pair. Hence the chance of at least one such hit is bounded below. At the first such observation the conditional chance of exiting upwards is at least $1/2$ by the Brownian hitting probability, proving the claim.

## 4. Selecting the observations

Take $r=\sqrt M$. Choose the skeleton up-steps from §1. At each level $j$ divide the interval $jr+[\epsilon r,2\epsilon r]$ into $\lceil2M\rceil$ equal bins. Assign the selected up-steps from that level successive distinct bins, in chronological order. Each bin has length comparable to $1/r$. Any observations made strictly within the corresponding crossings in their assigned bins form a strictly increasing subsequence, taking one observation per successful crossing. Bin endpoints have zero probability at the observation times.

Conditional on the entire sequence of skeleton signs and the auxiliary randomness for the selection, each selected crossing has probability bounded below to supply such a sample. Indeed at its start one may additionally condition on the past Brownian path and observations. Later signs after this crossing are independent of everything through its endpoint by the strong Markov property. The current upward sign only conditions on the exit being upwards, covered by §3. Formally one may fix a finite sign string through step $N$ and the auxiliary randomness to specify the bin, then use §3 and factor out the independent sign suffix. No independence of hits between crossings is needed. Thus the expected number obtained is at least $cMw$ and the number is always at most $2Mw$.

Finally take $w$ the largest power of two with
$$
 w\le \eta\sqrt n\left(\frac{\log\log n}{\log n}\right)^{3/4}
$$
for sufficiently small fixed $\eta>0$. By scaling $\mathbf E\tau_N=Nr^2=O(\eta^2 n)$, while $\mathbf P(T_{n-1}<n/2)=o(1)$ by the law of large numbers. Markov's inequality and the deterministic cap show that discarding all output on $\tau_N>T_{n-1}$ leaves expected length at least $c'Mw$. The cap again gives (1).
