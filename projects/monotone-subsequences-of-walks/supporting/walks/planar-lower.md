# A strict improvement on the planar greedy exponent

This is a proposed answer to the lower-bound part of [Angel, Balka and Peres, Question 5.2, p. 17](https://arxiv.org/pdf/1407.2860v3) in the plane. Their Theorem 3 and Lemma 4.2 give the exponent $1/3$ by repeatedly taking the first entrance into the positive quadrant. We show that for some absolute $\epsilon>0$ the Brownian exponent in the [fixed-dimension note](exponent.md) satisfies
$$
 \gamma_2\ge (1+\epsilon)/3.
$$
Thus the same improvement applies to simple random walks and the maximum Hausdorff dimension of coordinatewise increasing Brownian restrictions by the [transfer and attainment results](../../p5d-fixed-covariance.md). See the [matching strict improvement at the upper end](../../p5e-planar-restrictions.md), the [cone extension](wedge.md) and the [priority notes](PRIOR.md). We do not obtain a useful numerical value of $\epsilon$.

The proof works with standard planar Brownian motion $B$. Greedy entrances split the path into independent pieces. A long piece making a large positive displacement in the second coordinate can provide room below the new baseline for a chain hidden inside a later piece. We use this opportunity at every scale. Clipping the rewards and reserving an independent third of the pieces makes the gain quantitative.

## 1. Entrance estimates

Put $v=(1,1)$, $Q=[0,\infty)^2$ and $U=\mathbb R^2\setminus Q$. Start Brownian motion at the origin and stop at
$$
 \tau=\inf\{t\ge0:B(t)\in v+Q\}.
$$
The following estimates hold for $R\ge1$:
$$
 \Pr(\tau>R^2)\le C R^{-2/3},\qquad
 \Pr(B_2(\tau)\ge LR)\ge c_L R^{-2/3}                              \tag{1}
$$
for each fixed $L\ge2$. Also, for each fixed $D\ge10$, with probability at least $c_D R^{-2/3}$, $B-v$ enters the closed ball of radius $R$ about $(DR,-DR)$ before $\tau$.

Here are details. In the complex plane translate by $-v$ and map the wedge $U$ conformally to the upper half-plane by
$$
 z\longmapsto |z|^{2/3}\exp\big((2i/3)(\arg z-\pi/2)\big),
 \qquad \pi/2<\arg z<2\pi .
$$
The starting point maps to $iy$ with $y=2^{1/3}$. Conformal invariance up to time change and the Cauchy exit law from the half-plane give the second estimate of (1). For $H>y$ stop the half-plane motion when its height reaches $0$ or $H$. The probability of reaching $H$ is $y/H$, and the expected stopping time is $y(H-y)$. The horizontal displacement is an independent Brownian motion evaluated at this vertical stopping time, hence has second moment $y(H-y)$. Thus with probability at least $3y/(4H)$ the upper line is reached with horizontal coordinate at most $2H$ in absolute value. Take $H=2R^{2/3}$. In the original wedge divided by $R$, the corresponding positions belong to a fixed compact subset of $U$. From these positions Brownian motion has a uniformly positive probability to reach the ball about $(D,-D)$ of radius one before leaving $U$, by full support along polygonal paths and compactness. This proves the ball estimate.

Similarly, the probability of reaching radius $R$ in the translated wedge before exit is $O(R^{-2/3})$. Indeed in the half-plane use $H=R^{2/3}/2$ for large $R$. Unless the height first reaches $H$, the absolute horizontal coordinate must reach $H$ before stopping, of probability at most $y(H-y)/H^2$ by the maximal inequality. For the survival estimate, consider the expected time before $\tau$ spent in each annulus $r\le|B-v|<2r$ for dyadic $1\le r\le R$. The probability of entering is $O(r^{-2/3})$. Conditional on entry, the expected occupation is $O(r^2)$: at the first visit, and then at the first visit at least $r^2$ after the previous test, there is a uniform positive probability of entering $Q$ in translated coordinates within the next $r^2$ time units, by Gaussian scaling. Use closed annuli for these stopping times. The expected number of tests is bounded by a geometric series and the test intervals cover all visits. The same argument bounds the occupation of the unit disk by a constant. The sum is $O(R^{4/3})$. Applying Markov's inequality and adding the probability of reaching radius $R$ gives the first estimate in (1). In particular $\tau$ is finite almost surely. The same finiteness also follows directly from the radius estimate and Brownian unboundedness, before invoking the Cauchy exit law.

## 2. Anchored chains

Set $T_0=0$ and let $T_{i+1}$ be the first time after $T_i$ at which $B(t)-B(T_i)\in v+Q$. The stopped pieces between successive times, recentered at their starts, are iid. By (1),
$$
 \Pr(T_k>A k^3)\le C A^{-1/3}\qquad (A\ge1).
$$
Indeed remove durations larger than $A k^3$ by a union bound, then use Markov on the sum truncated there, since $\mathbf E(\tau\wedge x)\ll x^{2/3}$. By this estimate and Brownian scaling there is a fixed $C_0\ge1$ such that
$$
 \Pr\left(\sup_{0\le t\le T_k}\|B(t)\|_\infty>C_0 k^{3/2}\right)\le1/16      \tag{2}
$$
for all $k$.

Let $F_k$ be the maximum number of **steps** in a chain of times beginning at zero and ending at $T_k$, in which both spatial coordinates increase by at least one per step. This is finite by boundedness on the stopped interval, and measurable by compactness of the possible times after linear rescaling of the interval. The greedy chain gives $F_k\ge k$. Concatenating chains at shared endpoints adds their step counts.

For $0<\epsilon\le1/10$ set
$$
 H_k=k^{1+\epsilon},\qquad p_k=\mathbf E\min(F_k,H_k)/H_k .
$$
We will choose $\epsilon$ so that $p_k\ge1/4$ at every power of three. Consider a $k$ with $p_k\ge1/4$. Then $\Pr(F_k\ge H_k/8)\ge1/8$. Requiring also the displacement cap in (2) leaves probability at least $1/16$.

**Bonus event.** There is an absolute $\delta>0$ independent of $\epsilon$ and $k$ such that under this hypothesis
$$
 \Pr(F_{2k}\ge 4H_k)\ge\delta.                                      \tag{3}
$$
Write $R=k^{3/2}$ and fix $D=1000 C_0$, $L=4D$. Among the first $k$ pieces require one whose second-coordinate displacement is at least $LR$. The probability is bounded below by $1-e^{-c_L}$ since the individual probability is at least $c_L/k$ by (1).

Among the next $k$ pieces require one special piece as follows, using coordinates translated to the start of this piece and then by $-v$, so the process starts at $-v$ and stops at $Q$.

* It reaches the ball of radius $R$ about $(DR,-DR)$ before stopping.
* Starting upon entrance into that ball, it realizes 32 successive blocks, each comprising $k$ new greedy pieces **relative to the new starting point**, each having an anchored chain of at least $H_k/8$ steps and maximum sup displacement from the start of that block at most $C_0 R$.
* It then exits the wedge on the positive horizontal ray at first coordinate at least $LR$.

The first event has probability at least $c_D/k$. By restarting the unrestricted process at ball entrance, the second has conditional probability at least $16^{-32}$. On it, all inserted blocks lie in
$$
 [D/2,2D]R\ \times\ [-2D,-D/2]R
$$
in the translated coordinates, so the original stopping condition has not been reached during the insertion. The final exit has uniformly positive conditional probability by scaling from this compact rectangle inside the wedge, for example by the Cauchy exit law. Thus each special-piece trial has probability at least $c/k$. The event is measurable on the stopped piece itself, since if it exits before the prescribed blocks finish the trial fails. Consequently the $k$ trials are independent, and independent of the first $k$ pieces.

For a successful pair of events, the inserted chain in the special piece lies strictly above the original time-zero point in both coordinates, with margins at least one. Indeed the earlier large vertical displacement pays for the entire negative vertical region and all intervening greedy displacements are positive. The final horizontal exit likewise dominates every inserted point by at least one in both coordinates, even before any subsequent pieces. Thus prepend time zero and append time $T_{2k}$ to the inserted chain. The 32 blocks alone give $4H_k$ steps. This proves (3).

## 3. Amplification

Consider three successive blocks of $k$ pieces and let $Z_1,Z_2,Z_3$ denote their individual anchored rewards clipped at $H_k$. Always
$$
 \min(F_{3k},H_{3k})\ge Z_1+Z_2+Z_3
$$
by concatenation and $H_{3k}\ge3H_k$. Apply (3) to the **last two** blocks. On this event the left side equals $H_{3k}$, since $3^{1+\epsilon}<4$ and we may prepend the first greedy block. The gain over the right side is at least $H_k-Z_1$, independent of the bonus event. Hence
$$
 p_{3k}\ge \frac{3p_k+\delta(1-p_k)}{3^{1+\epsilon}}.
$$
Choose $\epsilon>0$ sufficiently small that $3^\epsilon\le1+\delta$, keeping $\epsilon\le1/10$. The right side at $p_k=1/4$ is at least $1/4$ and is increasing in $p_k$. Since $p_1=1$, induction proves the assertion.

On taking a fixed large $A$ we now have, for $k=3^j$, a probability bounded away from zero that $T_k\le A k^3$ and $F_k\ge k^{1+\epsilon}/8$. With probability tending to one the oscillation of the first coordinate in each unit interval up to $N=\lceil Ak^3\rceil$ is $O(\sqrt{\log N})$ by reflection and a union bound. Hence each unit interval contains at most $O(\sqrt{\log N})$ of the chain points. Retaining one per occupied interval and extending the horizon to the next power of two gives
$$
 a_{\lceil\log_2 N\rceil}\gg k^{1+\epsilon}/\sqrt{\log N}.
$$
The limit defining the exponent proves $\gamma_2\ge(1+\epsilon)/3$.
