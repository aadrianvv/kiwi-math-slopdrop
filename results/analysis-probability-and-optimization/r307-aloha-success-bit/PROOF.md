# One deterministic success-bit protocol for every arrival rate below $1/e$

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r307.md)

Proposed proof. The review is internal, not peer review or formal verification.

## 1. Model and result

[Foss, *Some open problems related to stability* (2009), §6](https://arxiv.org/pdf/0909.0462#page=6) asks for a positive recurrent random-access protocol at some positive Poisson rate when the next common attempt probability may depend only on the current one and whether the slot succeeded. An empty slot and a collision are indistinguishable. We give **one deterministic recursion** for the whole subcritical interval. The only random decisions needed by the protocol are the usual independent attempts of the messages.

Let $n$ be the number of messages at the beginning of a slot. With common attempt probability $p$ each of them independently attempts once; write $J$ for the indicator that exactly one attempts. The next backlog is $n+\xi-J$, with iid nonnegative integer arrivals $\xi$ independent of transmission randomness. Write $\lambda=\mathbb E\xi$.

**Theorem.** For every $0<\lambda<e^{-1}$, the same rule below makes the chain of backlog and attempt probability positive Harris recurrent and aperiodic, with convergence in total variation to its unique stationary law from any start. In the Poisson case the chain is irreducible on its specified state space. No other moment assumption on iid arrivals is needed.

An important prior result is [Foss, Hajek and Turlikov (2016), Theorem](https://hajek.ece.illinois.edu/Papers/FossTurlikovHajek15.pdf#page=4), also [arXiv:1304.7626](https://arxiv.org/abs/1304.7626). They stabilize prescribed compact subintervals of $(0,1/e)$ by a doubly randomized rule, using a fresh common random choice between two attempt scales. Our rule uses the same idea of comparing success rates at two scales, but the stages are deterministic, encoded by $p$ itself, and the rule is independent of the rate interval.

[Chebunin (2016), §2, Theorem 1 and Remark 1, p. 770](https://www.mathnet.ru/php/getFT.phtml?jrnid=semr&option_lang=eng&paperid=712&what=fullt#page=9) already gives an all-rate randomized existence result below $1/e$: it uses a common independent bit and a stronger jump condition $h(s)=o(\sqrt s)$. The point here is a **deterministic probability update**, not priority for a universal randomized rule. No assertion is made at $\lambda=1/e$.

Two separate results concern the randomized classes of Foss, Hajek and Turlikov, §4. The [fixed-separation threshold](THRESHOLD.md) treats one explicit family and refutes the converse of Conjecture 1 as printed. The [transient example](A3.md) refutes Conjecture 2 in the larger jump range allowed there. Neither uses the theorem in this file.

## 2. Rule

Write $s$ for a positive integer. Use probabilities
$$
p_0(s)=\frac{1}{s+\lfloor s^{7/8}\rfloor+1/2}\quad(s\ge1),\qquad
p_1(s)=\frac1s\quad(s\ge2).
$$
They identify the phase $i\in\{0,1\}$ and $s$ uniquely, since the reciprocal is half-integral versus integral and is strictly increasing within each phase. Set $h(s)=\max(2,\lfloor s^{1/3}\rfloor)$. The update is:

| Current phase | Nonsuccess | Success |
|:---:|:---|:---|
| $0$ | $(1,s+1)$ | $(1,s+h(s))$ if $s>1$; $(0,1)$ if $s=1$ |
| $1$ | $(0,s+1)$ | $(0,\max(1,s-h(s)))$ |

An entry $(i',s')$ specifies $p_{i'}(s')$ in the next slot. One can start at $p_0(1)$. There is no global clock, observed backlog, test packet, private arrival-age dependence or common random bit. The exceptional bottom rule avoids periodicity.

## 3. Two-slot drift

Fix the actual $\lambda$ **for the proof only**. Use
$$
V(n,s)=n+\frac{(n-s)^2}{n+\lambda s}=s f(z),\qquad
z=n/s,\qquad f(z)=z+\frac{(z-1)^2}{z+\lambda}.
$$
This is comparable to $n+s$ by homogeneity and positivity on the compact nonnegative unit simplex. Its partial derivatives are
$$
f'(z)=2-\frac{(1+\lambda)^2}{(z+\lambda)^2},
\qquad
g(z)=f(z)-zf'(z)=-2-\lambda+
\frac{(1+\lambda)^2(2z+\lambda)}{(z+\lambda)^2}.
$$
They are bounded, $g(1)=0$, and $g$ decreases strictly from $1/\lambda$ to $-2-\lambda$. In particular
$$
\lambda f'(0)+g(0)=\lambda f'(\infty)+g(\infty)=\lambda-2<0,\qquad f'(1)=1.
\tag{1}
$$

Write $\Delta$ for the change over the next **two** slots, from either phase. The Hessian is bounded by $C_\lambda/(n+s)$. Along a two-slot increment, $|\Delta s|=O(1+h(s))$, $\Delta n\ge-2$ and $|\Delta n|\le Z=2+\xi_1+\xi_2$. Thus the segment joining the initial and final states has coordinate sum at least $(n+s)/2$ for all large $n+s$. Taylor expansion and the bounded gradient yield, uniformly as $n+s\to\infty$,
$$
\mathbb E\Delta V=f'(z)\mathbb E\Delta n+g(z)\mathbb E\Delta s+o(1).
\tag{2}
$$
Indeed the expected remainder is bounded by a constant times
$$
\frac{(1+h(s))^2}{n+s}+\mathbb E\left[Z\min\left(1,\frac{Z}{n+s}\right)\right]=o(1).
$$
For $Z\le n+s$ use the quadratic bound and for larger $Z$ the linear bound. This uses only the first moment.

Suppose first $s\to\infty$, with no restriction on $n$. Define
$$
q(z)=ze^{-z},\quad
\epsilon=1-s p_0(s)\sim s^{-1/8},\quad
q_0=q((1-\epsilon)z),\quad q_1=q(z).
$$
For these two slots the phases alternate, and the lower truncation does not act. We claim
$$
\begin{aligned}
\mathbb E\Delta n&=2\lambda-q_0-q_1+o(1),\\
\mathbb E\Delta s&=2-q_0-q_1+h(s)(q_0-q_1)+R,\qquad
|R|\le q_0+q_1+o(1).
\end{aligned}
\tag{3}
$$
Here and below the small errors are uniform in the starting backlog and phase.

To check (3), the exact success probability is $Q(n,p)=np(1-p)^{n-1}$ for $n>0$, zero otherwise. For $p\le1/2$,
$$
|Q(n,p)-q(np)|\le C p
$$
uniformly in $n$, by expanding $\log(1-p)$ and bounding $(np)(1+np)e^{-np}$. Between slots the mean absolute change in $n$ is at most $1+\lambda$. The change in $s$ is at most $1+h(s)$ and hence each probability function changes by relative $O((1+h(s))/s)$, including the floor in $p_0$ (use the mean value theorem on $s^{7/8}$ and a unit rounding error). The functions $q'$ and $zq'(z)$ are bounded. Consequently each phase's unconditional success probability over the two slots differs from its displayed $q_i$ by $O((1+h(s))/s)$. Even multiplied by $h(s)$ this is $o(1)$. Finally the second slot's jump size $h$ differs from its starting value by at most one for large $s$, since $(s+O(1+h(s)))^{1/3}-s^{1/3}=o(1)$. This last error is incurred only on a second-slot success. Summing gives (3).

The crucial term in (2) is
$$
h(s)g(z)\big(q_0-q_1\big).
\tag{4}
$$
For $z>0$ the difference changes sign from negative to positive at
$z_\epsilon=-\log(1-\epsilon)/\epsilon=1+O(\epsilon)$.
Thus (4) is nonpositive except possibly for $1<z<z_\epsilon$. There $g(z)=O(\epsilon)$ and $q_0-q_1=O(\epsilon^2)$ by $q'(1)=0$. Its positive part is at most $O(h(s)\epsilon^3)=o(1)$. For any sequence $z\to z_0\in(0,\infty)\setminus\{1\}$ the term tends to $-\infty$, since $(q_0-q_1)/\epsilon\to-z_0q'(z_0)$ and $h(s)\epsilon\to\infty$.

These facts settle every subsequential limit of $z$ in $[0,\infty]$. At 0 and infinity, $q_0,q_1,R\to0$, and (1) gives limiting upper drift $2(\lambda-2)<0$. At 1, $g(z)\to0$ and the limiting upper drift is $2(\lambda-e^{-1})<0$. At any other positive finite limit the drift tends to $-\infty$. If $s$ stays bounded while $n\to\infty$, both successes have probability tending to zero, since there are only finitely many possible probability values in the two slots and $n$ can fall by at most two. We again get drift tending to $2(\lambda-2)$. By subsequences, (2) has a strictly negative upper bound outside a finite set.

## 4. Recurrence, the communicating class and aperiodicity

By the two-step drift, from every state the expected time to hit a fixed finite set is finite (sum the drift for the two-slot skeleton stopped on that set). The expected $V$ after any fixed number of steps from that set is finite. We verify explicitly that the finite set can be replaced by a single accessible state.

Let $o=(n,i,s)=(0,0,1)$. Since $0<\lambda<1$, arrivals of zero and of some integer $b\ge1$ both have positive probability. From phase 1 go first to phase 0. For phase 0 with $s>1$, request a nonsuccess with $b$ arrivals and then a success with zero arrivals. This has positive probability and returns to phase 0 with strictly smaller $s$, since $h(s+1)\ge2$. At phase 0 and $s=1$ drain any remaining backlog by successes with zero arrivals. All probabilities in the table lie strictly between zero and one. This reaches $o$. From the finite drift set these paths have uniformly bounded lengths and probabilities bounded below. On failure, return to that set using the drift estimate and repeat. The expected cost of an attempt including return on failure is uniformly finite by the bounded path lengths and finite first moment. Thus $o$ has finite mean hitting and return times, and its communicating class is the unique closed class, reached almost surely from any state.

From $o$ take a nonsuccess with $b$ arrivals, then a success with either zero or $b$ arrivals; phase 0 and $s=1$ have been restored. Drain the backlog as above. These give returns in $b+1$ and $2b+1$ steps, which are coprime. The usual countable-state recurrence theorem now gives the conclusion, including total variation convergence. For Poisson arrivals, any backlog can be set on the last slot of a failure path from empty, giving every odd $s$ in phase 0 and every even $s$ in phase 1 (at $s=1$ use the two-step return with the desired last arrivals). From phase 1 at $s=4$ a success reaches phase 0 at $s=2$, with arbitrary final backlog available. Repeated failures from there give all remaining states. Thus the literal Poisson chain is irreducible.

## Reviewed companion from the December campaign

Direct full read: h=s^a−1, ε=s^(−b)/2, 3/4<a<1 and 1−a<b<a/2. F=−K(s+R)^(2−2a) has positive drift uniformly by j imbalance O(ε) and second-order term j, inverse supermartingale controls rare negative jumps in low and high n regimes, Poisson forcing gives finite visits to each compact set. Source Conjecture 2 already closed by incumbent integer C=1, a=9/10,b=2/5, which additionally proves backlog speed λ. The new family covers arbitrary real C>0 and broader exponents. See [foss-hajek-turlikov-aloha-conjecture-two-counterexample](supporting/foss-hajek-turlikov-aloha-conjecture-two-counterexample.md).

## Reviewed companion from the December campaign

Direct full read supports slow-step generalization h=o(√s) for strict λ threshold sides under iid finite mean arrivals: homogeneous Lyapunov and uniform Taylor remainder, negative drift outside compact rectangles for subcritical λ; inverse Lyapunov positive drift, truncated moments and repeated forcing for supercritical λ. Existing THRESHOLD gives explicit reset rule including Poisson equality. See [foss-hajek-turlikov-aloha-fixed-probe-threshold](supporting/foss-hajek-turlikov-aloha-fixed-probe-threshold.md).
