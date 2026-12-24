# Adaptive limited polling: even all power moments can miss the stability boundary

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r233.md)

Proposed proof. The review is internal, not peer review or formal verification.

We address the distribution-dependence conjectures in [§§5–5.1, pp.16–17 of Chernova, Foss and Kim, *On the Stability of a Polling System with an Adaptive Service Mechanism*](https://arxiv.org/pdf/1105.2069#page=16) ([journal version](https://doi.org/10.1007/s10479-011-0963-7)). The questions concern the direct-switch time derivative on a given fluid face and the insufficiency of finitely many moments to determine stability in the [three-station system of §2](https://arxiv.org/pdf/1105.2069#page=3).

**Theorem.** There are two such systems, with identical power moments of every nonnegative integer order for every primitive, such that one is positive Harris recurrent and the other is transient with the first queue growing at least linearly. Only the interarrival law at queue 2 changes. With queue 1 permanently loaded the two systems have distinct almost sure limiting fractions of reduced cycles and distinct fractions of time in the direct switch from 1 to 3; the fluid derivatives in §5 need not agree even with the same set of positive fluid queues.

There is also a separate version with the queue-2 interarrival moment generating functions finite on the entire real line, matching any **prescribed finite** list of power moments and real exponential moments of the varied law. The first, all-power-moments example is moment-indeterminate and does not have positive exponential moments. No complete criterion for arbitrary primitives is claimed.

The related [Chernova–Foss–Kim example (2012 preprint)](https://arxiv.org/abs/1205.6234) exhibits dependence on a service-time transform in a **two**-queue adaptive system. The [Kim–Kim cyclic result (2015)](https://www.aimsciences.org/article/doi/10.3934/jimo.2015.11.763) treats 1-limited service. Here we retain the original three-queue routing and use 2-limited service exactly at the station controlling the skip.

## 1. Primitives

Cycles begin at queue 1. A standard cycle visits $1,2,3,1$; after a standard cycle finding queue 2 empty, the very next cycle is reduced, $1,3,1$, and the following cycle is standard. After a nonempty visit to 2 the next cycle is standard. The occupancy at 1 or 3 never overrides this rule. In particular, an empty queue 1 does not prevent a scheduled skip. The first cycle is standard. All buffers are infinite. In the order $1\to2$, $2\to3$, $3\to1$, $1\to3$ take deterministic walking times
$$
                 0.3,\quad0.4,\quad0.3,\quad0.3 .
$$
Thus the standard and reduced walking totals are $1$ and $0.6$. The service limits are $(1,2,1)$, with service continuing until empty or the limit, whichever comes first. Each service takes deterministic time $\varepsilon\in(0,0.001]$, chosen below. At queues 1 and 3 use independent Poisson arrivals. At 2 take an independent renewal process with iid gaps $G$. All primitive sequences satisfy the mutual independence requirement. Compare two choices:

* A: every gap is at least 3.
* B: every gap is at least $1.1$, with probability $\alpha>0$ of a short gap in $[1.1,1.2]$.

Both gap laws have the same finite mean $g$, finite second moment, and a density bounded below by a positive constant on intervals of arbitrarily large length arbitrarily far to the right. In particular all interarrival laws have unbounded support and are spread out as in the source. We construct moment-matched versions in §5.

Set
$$
       \delta=\alpha^{40}/40,\qquad
       c_A^*=\frac{g-0.2}{0.8g},\qquad
       c_B^*=\frac{g-0.2+0.2\delta}{(0.8+4\varepsilon)g}.
$$
Choose $\varepsilon$ sufficiently small that $c_B^*>c_A^*$, possible by the strict margin at zero. Use common rates
$$
       \lambda_1=(c_A^*+c_B^*)/2,\qquad \lambda_2=1/g,\qquad
       \lambda_3=0.1.
$$
In particular $\lambda_3<c_A^*$. We will bound the cycle frequency from above by $c_A^*$ in A and, after regularization of queue 2, from below by $c_B^*$ in B. These estimates tolerate arbitrary patterns of nonempty visits to queues 1 and 3.

## 2. A forced double service

The time between starts of consecutive polls at 2 lies in $[1,1.004]$ after a nonempty poll, and in $[1.6,1.604]$ after an empty poll. This counts at most four services in either interval, including visits to 1 and 3 in the skipped cycle. Starting in any finite state, an empty poll at 2 eventually occurs: otherwise from some point there is at least one service there every $1.004$ time units in the long-run rate sense, more than the maximum arrival rate $1/1.1$. Any initial residual times can be discarded in this argument.

After an empty poll, every visit to 2 clears that queue. Indeed, up to $1.604+2\varepsilon<2.2$ time units after the empty poll there can be at most two arrivals. Thus a visit serving two leaves none behind, and a visit serving just one also leaves none. Following a clearing nonempty visit the next poll is within $1.004$, so from the preceding clearing to that next poll plus the two possible service times is less than $1.1$; there can be at most one arrival in that span. Induction applies. In particular after the first empty poll the queue size at 2 is at most two, and in A there are no double services. Endpoint coincidences may be resolved by any fixed nonanticipating convention: the bounds above have strict slack and new gaps have densities.

In B, any block of 40 consecutive short gaps **forces a double service** at 2 in a full cycle internal to the time block. To see this, write the arrival times of the block $a_0,\dots,a_{40}$; $a_{40}-a_0\ge44$. The first poll at 2 at or after $a_0+2$ occurs by $a_0+3.604$. Look for an empty or a double among that poll and the next 29. If all 30 are positive singles, the last is no later than $a_0+3.604+29(1.004)<a_0+33$. After the first visit clears the queue, the 29 later polls require at least 29 new arrivals. Even allowing both endpoints and extending to the end of the last visit, this gives an interval of length at most $29(1.004)+2\varepsilon<29.12$, whereas 29 arrivals span at least $28(1.1)=30.8$.

Hence the first empty or double occurs at a time $s\in[a_0+2,a_0+33]$. A double suffices. For an empty poll let $s'$ be the previous start at 2. Then $s'>a_0$, $s\ge s'+1$, and the previous visit has ended by $s'+2\varepsilon$. There are at least two arrivals after $s'+2\varepsilon$ by $s'+2\varepsilon+2.4<s+1.6$. As the poll at $s$ is empty they both occur after that poll, so the next standard visit finds two. This next visit begins by $s+1.604$. In both cases the cycle containing the double is strictly inside the block, since any single cycle lasts at most $1.004$.

## 3. Cycle rates and transience

On an interval of length $t$, let $C$ be the number of cycles entirely in the interval, $P$ the number of those with positive service at 2, and $R$ the number reduced. Then $|C-2R-P|\le1$: each standard cycle empty at 2 is followed by precisely one reduced cycle, with only the endpoints possibly unmatched. Walking time in these cycles is $C-0.4R=0.8C+0.2P+O(1)$. Counting at most four services per cycle and at most two boundary cycles gives, after any initial residual period,
$$
        0.8C+0.2P-1\le t\le(0.8+4\varepsilon)C+0.2P+4.            \tag{1}
$$

In A the bounded queue at 2 and absence of doubles after its first empty poll give $P/t\to1/g$ almost surely on growing prefixes, by the renewal strong law. Consequently $\limsup C/t\le c_A^*$. There is at most one departure from 1 per cycle. The Poisson strong law gives
$$
             \liminf_{t\to\infty} Q_1(t)/t\ge\lambda_1-c_A^*>0
             \qquad\text{a.s.}
$$
This is transience in the sense of the source.

In B consider an interval from a queue-2 arrival to the arrival $N$ gaps later, after the first empty poll. Take $N$ divisible by 40, set $T_N$ equal to the sum of those gaps, and let $H_N$ count disjoint successive 40-gap groups all of whose gaps are short. Each good group pays for a different double in a complete cycle. There are at most $N+3$ available queue-2 customers counting initial inventory and endpoints. Thus $P\le N+3-H_N$. By (1),
$$
       C\ge Z_N=\frac{T_N-0.2N+0.2H_N-10}{0.8+4\varepsilon}.       \tag{2}
$$
Given the arrival-epoch history without unused future gaps, the $N$ gaps are fresh, $\mathbb E H_N=N\delta$, and $\mathbb E T_N=Ng$. In particular the strong law applied to successive groups and gaps gives $\liminf C/t\ge c_B^*$ on growing prefixes (the same limit bound holds between group endpoints). These estimates also hold when queue 1 is always full.

## 4. Positive Harris recurrence and the loaded comparison

We detail the recurrence argument to address both the continuous arrival phases and the residual-time convention of §2 of the source.

**Drift at queue-2 arrivals in B.** Initially work with the natural history, revealing arrivals as they occur, not recording unused interarrival times. At arrivals to 2, the post-arrival queues and server variables form a Markov chain: the new queue-2 gap is fresh and the other streams are Poisson. We may start after the first empty poll at 2; from any prescribed finite residual state we may also wait past the three first prescribed arrivals and any initial server residual before starting. The recurrences below apply from every such history.

For $i=1,3$ let $A_i$ be the number of arrivals to $i$ in the next $N$ gaps. Conditional on $T_N$ they are Poisson with means $\lambda_i T_N$. Writing $Q'_i$ for the queue at the end of the interval,
$$
                 Q'_i\le(Q_i-C)^+ + A_i\le (Q_i-Z_N)^+ + A_i .
$$
Each complete cycle removes one unit whenever that queue is still nonempty; an initial service in progress only helps. Choose $N$ a sufficiently large fixed multiple of 40. By (2), $Z_N\ge0$ deterministically and
$$
   \mathbb E[Z_N-A_i]=Ng(c_B^*-\lambda_i)-10/(0.8+4\varepsilon)
              \ge \kappa>0 .
$$
The second moments of $A_i,Z_N$ are bounded by constants independent of the state. Expanding the preceding bound, $V=Q_1^2+Q_3^2$ satisfies
$$
         \mathbb E[V'-V\mid\text{history}]\le -2\kappa(Q_1+Q_3)+K_0.              \tag{3}
$$
This uses only $(x-z)_+^2\le x^2-2xz+z^2$ and $(x-z)_+\le x$ for $x,z\ge0$. Fix a finite $D_0$ making the drift at most $-1$ outside $Q_1+Q_3\le D_0$. Stopping (3) at the first entrance shows finite expected number of $N$-gap checks to entrance, bounded by the initial $V$ for a start outside. After a single further gap from inside, the expected $V$ remains uniformly bounded by the second-moment bound on one gap's arrivals.

**A common regeneration law.** At an entrance to the bounded set, use the next single gap as a trial. In the absence of arrivals to 1 and 3, a sufficiently long gap at 2 empties all three queues within a deterministic bounded time $D_1$: queue 2 starts with at most two and is polled at least every $1.604$, while each other queue receives a visit per cycle. The server thereafter follows the alternating empty standard and reduced cycles, a deterministic periodic motion of period $1.6$. Increase $D_1$ to allow a complete transition to this motion. Take a fixed interval of gap lengths beyond $D_1$ of length $1.6$ on which the density is bounded below. On it the joint law of the gap and no Poisson arrivals during that gap has density bounded below by a common $b>0$. Thin this event to constant density $b$ using an independent mark. The success probability is then constant, say $\gamma\in(0,1)$, and the post-arrival state at success has common law: one new unit at 2, the other queues empty, and a uniform phase on the empty periodic trajectory just when the arrival occurs. The initial phase shift does not matter because the interval spans a full period.

After a failed trial, start the $N$-gap checks afresh. The expected number of gaps to another trial is uniformly bounded, also conditional on failure, by (3) and the uniform one-gap estimate divided by $1-\gamma$. Thus a success occurs almost surely, and from the common law the expected number of gaps between successes is finite. The same holds for elapsed time by Wald's identity for the fresh iid gaps: the decision to include each next gap is made before drawing it, using the trial implementation that checks success at the end of that gap. The marks merely identify a minorization; they are not used in the polling protocol.

**From the embedded process to the state in the source.** Here are details accounting for the possibility that the final gap length of a successful trial and its ending phase are dependent. At queue-2 arrival epochs, form the split chain with a success marker on the *departure* from a bounded trial state, sampling the Bernoulli branch before drawing that transition's gap and Poisson path from the corresponding conditional law. The destination reduced state on success has the common law just described, independent of the pre-transition history. For the embedded states, after a success the blocks of states up to and including the next departure marked successful thus have the usual regenerative law. Equivalently, blocks of embedded **states** starting just after one success and ending just before the next successful transition's destination are iid; the trial counter resets at each success. No independence of the successful transition's full physical path and its own destination is asserted.

For clarity, include the trial-check counter in the embedded state. The expected occupation per embedded block divided by its finite expected number of epochs is an invariant probability for the unsplit transition of this augmented chain: the inclusion of an epoch in a block is decided before its outgoing transition is sampled, and boundary states have the same law, so the one-step invariance identity telescopes. The stationary embedded chain is ergodic by the regenerative law of large numbers for bounded state functions, from every start after regularization. The intervening physical path segments, including all arrival marks, can be sampled conditionally on the consecutive states using the original transition kernel with its path marks. Conditional on a two-sided stationary embedded chain these segments are independent: this follows from ordinary Markov factorization, or one may generate them with a separate iid sequence of uniforms. This marked sequence is stationary ergodic (a factor of the product with an independent Bernoulli shift).

To obtain a continuous-time stationary law, weight each marked interval by its length and place the time origin uniformly within it; the normalizer is $g$. Equivalently integrate the time-shifted path over one interval and divide its expectation by $g$. This construction is stationary by telescoping adjacent intervals and ergodic by the ergodic theorem on the marked sequence applied to interval integrals. Attach to every time the residual times of the next arrivals, read from the marked future, as well as the actual server state. These are measurable shift-equivariant functions of the full path, so the ergodic statement still holds. The path has the prescribed residual-state dynamics: from an embedded epoch the new gap and Poisson paths have their unconditioned kernel when the auxiliary marks are ignored. In the occupation construction at a deterministic offset $s$ the sole additional condition is that this gap exceed $s$. Once the three next arrival times are recorded, subsequent gaps of each input are fresh and independent, and the server evolves deterministically between events. Integrating over offsets preserves this transition rule.

Finally, from any finite prescribed residual state a successful trial occurs almost surely after the initial residuals pass and queue 2 regularizes. The future marked physical path **from the destination onward**, without its incoming segment, then has the same law as from the common embedded restart. The stationary embedded construction also reaches such a success almost surely. Therefore for every set of positive stationary full-state probability the almost sure positive asymptotic occupation fraction holds from the common restart and hence from every start; residuals on the future path only require that future. This proves Harris recurrence and, with the invariant probability, positive Harris recurrence. This argument does not treat the trial successes as stopping times for a filtration already displaying unused residuals.

**Loaded system and fluid interpretation.** Hold queue 1 permanently full, serving exactly one customer there per cycle. In either A or B, queue 3 alone satisfies the preceding quadratic drift argument, even using just $C\ge t/1.004-2$ on any interval and $\lambda_3=0.1$. The trial construction now empties queues 2 and 3, and the uniform phase is taken over period $1.6+2\varepsilon$ because of queue 1's two services. Thus the same occupation argument gives deterministic almost sure limits of cycle, reduced-cycle and departure rates. For counts this follows by the ergodic theorem on the marked segments, which have integrable length and a number of cycles bounded by a constant times one plus that length. The departure rates from 2 and 3 equal $\lambda_2,\lambda_3$, respectively: the arrival rates obey the strong law, and in the stationary version queue size divided by elapsed time tends to zero in probability, identifying the almost sure difference of rates. The limits transfer after a successful trial to all starts.

Write $c$ and $r$ for cycles and reduced cycles per unit time in a loaded system. Then
$$
               1=(1+\varepsilon)c-0.4r+\varepsilon(\lambda_2+\lambda_3).
$$
By §3, $c_B\ge c_B^*>c_A^*\ge c_A$. Therefore $r_B>r_A$ and $r_B/c_B>r_A/c_A$; for the latter use $1-\varepsilon(\lambda_2+\lambda_3)>0$. The time fraction in the direct switch is $0.3r$. In the original unsaturated systems start queue 1 with $n$ customers and the other queues empty. For a fixed sufficiently short interval of scaled time, say $0\le t\le1/4$, queue 1 cannot empty before $nt$ since each cycle takes at least $0.6$. Couple to the loaded system there. The strong laws, uniformly on this compact scaled interval by monotonicity of the cumulative processes, give fluid queues $(1+(\lambda_1-c)t,0,0)$ and direct-switch fluid time $0.3rt$. In particular the fluid comparison is on the same face in both examples, not just between different stability classifications.

## 5. Matching the moments

**All nonnegative integer moments.** Fix $b=4$ and consider the entire product
$$
      f(z)=\prod_{j=0}^\infty(1-z b^{-j})=\sum_{k\ge0}(-1)^k a_k z^k .
$$
The product converges uniformly on compact sets by summability; $a_k>0$ are the elementary symmetric sums in the positive $b^{-j}$. Since $f(1)=0$, the even and odd masses $\sum_{k\text{ even}}a_k$ and $\sum_{k\text{ odd}}a_k$ are equal to the same finite $M>0$. In B choose $K$ among the even indices with probabilities $a_k/M$, and in A among the odd indices with probabilities $a_k/M$. Set $G=b^K W$ with $W$ an independent uniform on $[1.1,1.2]$, using independent copies for successive gaps.

All moments exist by absolute convergence of the series at every finite argument. For every integer $j\ge0$ the difference of the $j$th moments, B minus A, is $\mathbb E[W^j] f(b^j)/M=0$. In A every gap is at least $4.4$, and in B the $K=0$ component has positive probability and is short. Both densities have the required long intervals, since the width of a component is $0.1 b^k$. For any positive exponential parameter the transform diverges: $a_k\ge b^{-k(k-1)/2}$ by taking the first $k$ factors. The two gap laws satisfy every hypothesis of the construction.

**Finite lists with entire moment generating functions at queue 2.** Fix any finite list of functions $x^j$ for nonnegative integers $j$, and $e^{s x}$ for real $s$, and include $1,x,x^2$ in the list. Write $v(u)$ for the vector of their expectations at $u+W$, where $W$ is as above. Every coordinate is real analytic in $u$ on the real line. Hence $v(0)$ belongs to the linear span of $\{v(u):u>3\}$: any linear functional annihilating the latter family annihilates $v(0)$ by analytic continuation. Choose a finite representation $v(0)=\sum_i d_i v(u_i)$ with $u_i>3$. The finite signed measure
$$
                 \mathcal L(W)-\sum_i d_i\,\mathcal L(u_i+W)
$$
integrates the whole list to zero. Its positive and negative parts have equal nonzero mass because the constant is included and only the positive part has support in $[1.1,1.2]$. Normalize the two parts to probabilities B and A, respectively. Mix both with the same probability $1/2$ of drawing $3+|Z|$, where $Z$ is standard normal. This preserves the equalities, gives the required unbounded spread-out interarrival laws and long intervals of positive density, and retains a positive short-gap probability in B only. The queue-2 laws now have finite transforms at all real arguments. This is a separate pair for each prescribed list; it is not an all-moments assertion in a moment-determinate class.
