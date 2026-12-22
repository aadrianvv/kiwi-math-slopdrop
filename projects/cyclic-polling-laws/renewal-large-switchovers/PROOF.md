# Large switch-overs with renewal input: a positive theorem and the scope of the branching assumption

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r235.md)

Proposed proof. The review is internal, not peer review or formal verification.

[Boon, Boxma and Winands, *Queueing Systems* 68 (2011), 365–374](https://doi.org/10.1007/s11134-011-9247-9), [Conjecture 4.2 and Open Problem 2](https://arxiv.org/pdf/1408.0142#page=5), write:

> A cyclic polling system with general (renewal) arrival processes converges to a deterministic cyclic system when the deterministic switch-over times tend to infinity.

Their §4 concerns branching-type disciplines and their §4.1 scales time and counts by total switch-over time $S$, with the switch-over proportions fixed. The branching assumption in §2 is formulated in a **Poisson** model. There is a distinction between the following two interpretations.

* For the standard gated and exhaustive disciplines, including any fixed mixture by queue, we prove the conjectured deterministic cycle and the waiting-time law in their equation (7). More generally, the proof applies when an asymptotic replacement proportion survives under the renewal inputs. In particular it applies if a genuine iid replacement property with a fixed offspring law of that mean holds under those inputs.
* Requiring only that a fixed discipline have the iid offspring property **under Poisson input** is not sufficient after replacing the arrivals by general renewals. We give an arrival-sensitive counterexample with deterministic, queue-local FCFS decisions, positive deterministic service times, positive switch-over proportions, and nonlattice continuous interarrivals. The scaled queue length even at its own polling epochs does not concentrate.

The positive theorem assumes stationary versions of the systems, as specified below; it does not infer stationary existence for arbitrary disciplines from the load inequality. See also [ORdős #105](https://ordos-problems.github.io/problems/polling-renewal-large-switchover-limit.html). The counterexample does not contradict the positive result for the customary disciplines. No assumption that the authors intended to include all arrival-sensitive disciplines is needed.

## 1. Positive result

Use a fixed finite set of queues, independent stationary renewal inputs of positive finite rates $\lambda_i$, and independent iid service demands at each queue of positive finite mean $b_i$, independent of the arrivals. Set $\rho_i=\lambda_i b_i$, $\rho=\sum_i\rho_i<1$. Visits are cyclic in fixed order. Deterministic switch-overs after successive visits have durations $s_i S$ where $s_i>0$ and $\sum_i s_i=1$. During a visit the server serves consecutively in FCFS order until the discipline ends the visit, with no idle time within the visit. Use stationary versions as in the question, with finite queues and visits almost surely, and every customer eventually served. We require no finite mean queue length and no second moments. For instantaneous decisions at coincident epochs fix a consistent convention.

Let $X_i,Y_i$ be the counts of class $i$ at the start and end of its visit in a typical cycle, sampled at the beginning of a queue-1 visit (the cycle Palm law). Assume there are constants $0<\Phi_i\le1$ with
$$
\frac{Y_i-(1-\Phi_i)X_i}{S+X_i}\ \xrightarrow{\mathbb P}\ 0 .
\tag{1}
$$
This is a local service condition, not an assumption that $X_i/S$ or a visit duration concentrates. We verify it below for the standard disciplines.

**Theorem.** Under (1) the cycle length divided by $S$ converges in probability and in mean to $C=1/(1-\rho)$. In each fixed finite collection of consecutive cycles the scaled visit lengths and queue-length paths converge in probability to the deterministic periodic cycle described below. Each visit to queue $i$ takes $\rho_i C$ scaled time, and
$$
\frac{X_i}{S}\xrightarrow{\mathbb P}\lambda_i H_i,\qquad
H_i=\frac{(1-\rho_i)C}{\Phi_i}.
\tag{2}
$$
In the limit queues receive fluid at rates $\lambda_i$ throughout; during its visit queue $i$ serves fluid at rate $1/b_i$. At an arbitrary stationary time the only residual randomness in this limit is a uniform phase on the period. For a typical arrival to queue $i$, its waiting time $W_i$, excluding service, satisfies
$$
\frac{W_i}{S}\ \xrightarrow{d}\ \mathrm{Uniform}\,[H_i-(1-\rho_i)C,\ H_i].
\tag{3}
$$

### 1.1. Primitive laws at polling epochs

Let $\gamma$ be the stationary intensity of cycle starts, and use $\mathbb E^\circ$ for Palm expectation. Write $C_S$ for a cycle duration, $V_i$ for its visit lengths, and $D_i$ for its numbers of customers served. Then
$$
\gamma\mathbb E^\circ C_S=1,\qquad
\gamma\mathbb E^\circ D_i=\lambda_i,\qquad
\gamma\mathbb E^\circ V_i=\rho_i .
$$
Indeed consecutive cycles partition time; for the other identities assign each arrival and its service work to the cycle of its service start. Stationarity gives equal sent and received mass per unit time. This mass-transport identity follows by summing expected mass from $[0,1)$ to each integer translate and translating each term back, using nonnegativity. The same argument applies to cycle time intervals. The intensity is positive since the cycles are finite and cover the line, and finite since successive starts are separated by at least $S$. Since $C_S=S+\sum_i V_i$,
$$
\gamma=(1-\rho)/S,\qquad
\mathbb E^\circ(C_S/S)=C .
\tag{4}
$$
The Palm distribution is stationary under shifting to the next cycle, by assigning each cycle to its successor. It also gives the correct typical queue-$i$ visit upon shifting to that visit, one per cycle.

Under ordinary stationary time, on any bounded multiple of $[-S,S]$, counts and total arriving service work in **all** subintervals differ from their rates times the interval lengths by $o_{\mathbb P}(S)$. This is the renewal and marked renewal law of large numbers on both sides of the origin, uniformly by monotonicity on a finite mesh and then mesh refinement. The primitives have laws independent of $S$. The same statement holds under the cycle Palm law. Indeed the Palm probability of any failure on $[-LS,LS]$ is the expected number of failing starts in $[0,S)$ divided by $\gamma S$. There is at most one such start, and failure there implies failure for the unshifted all-subinterval bound on $[-LS,(L+1)S]$. The divisor is $1-\rho$, not a vanishing probability. Thus the uniform estimates apply to the random visit and switch intervals in a fixed number of adjacent cycles, by tightness from (4). In particular no PASTA argument for renewal input is involved.

### 1.2. Verifying and using the replacement proportion

Exhaustive service has $Y_i=0$ and $\Phi_i=1$. Under gated service $D_i=X_i$ is tight on scale $S$ by (4) and arrival balance. The $X_i$ customers come from the preceding cycle. Their work is $b_i X_i+o_{\mathbb P}(S)$ by the preceding uniform estimates, and $Y_i$ is the arrivals during this work, hence $\rho_i X_i+o_{\mathbb P}(S)$. This gives $\Phi_i=1-\rho_i$. Endpoint inclusions do not affect the scaled estimates: the uniform primitive limits are continuous. If instead, conditional on the gate, its same-queue replacements really are a sum of $X_i$ iid finite-mean variables with fixed distribution (independent of the gate size and $S$) of mean $1-\Phi_i$ under the actual arrival model, (1) follows directly from the weak law for large $X_i$ and tightness for bounded $X_i$.

Under (1), $X_i/S$ is tight because $D_i\ge X_i-Y_i$, $D_i/S$ is tight by the first moment identities, and $\Phi_i>0$. Thus the error in (1)'s numerator is $o_{\mathbb P}(S)$. FCFS with no losses implies the $X_i$ queued arrivals are the most recent $X_i$ arrivals before the visit. With arbitrarily high probability they are contained within a sufficiently large bounded multiple of $S$ before it, by tightness and the primitive law at positive rate. The same estimates therefore apply to the contiguous segment of arrival marks served in this visit, giving
$$
V_i=b_i D_i+o_{\mathbb P}(S),\qquad
Y_i=X_i-D_i+\lambda_i V_i+o_{\mathbb P}(S).
$$
These arguments apply to any fixed number of cycles by Palm stationarity. Consequently
$$
V_i=d_i X_i+o_{\mathbb P}(S),\qquad d_i=\frac{b_i\Phi_i}{1-\rho_i}.
\tag{5}
$$
They also give a uniform estimate for the partial service counts during the visit: the work of every served prefix differs from $b_i$ times its count by $o_{\mathbb P}(S)$ uniformly. The largest single demand in that segment is $o_{\mathbb P}(S)$ by continuity of the uniform work limit. Thus, until the visit ends, service drains that queue at scaled rate $1/b_i$ up to a uniform vanishing error.

### 1.3. Stability of the deterministic cycle map

On the scaled vector of queue lengths just before visiting $i$, the deterministic visit map is linear. It sends its own coordinate $x_i$ to $(1-\Phi_i)x_i$, and adds $\lambda_j d_i x_i$ to each other coordinate $x_j$. The following switch adds $\lambda_j s_i$ to every coordinate. The consecutive maps around the cycle give an affine map $x\mapsto Bx+v$. By (5) and the uniform primitive bounds, the actual consecutive scaled cycle-start vectors satisfy this recursion with an $o_{\mathbb P}(1)$ additive error on every fixed number of steps. All their coordinates are tight by the own-visit bounds and the arrivals during a cycle.

In the norm $\|x\|_b=\sum_i b_i|x_i|$, $B$ has operator norm at most
$$
1-(1-\rho)\min_i\frac{\Phi_i}{1-\rho_i}<1 .
$$
Indeed for a nonnegative vector, ignoring affine inputs, a visit decreases this norm by $(1-\rho)d_i x_i$. Each coordinate at its own visit is at least its initial value, since preceding visits only add to it. Then use positivity of $B$ for general signed vectors. There is a unique fixed point. Iterating any fixed number of steps back from the Palm origin, the error is $o_{\mathbb P}(1)$ and the initial discrepancy is tight with a geometric multiplier. Letting the number of steps grow after taking the scale limit gives convergence to the fixed point.

At a deterministic fixed cycle of length $L$, balance requires $\lambda_i L$ services at each queue, taking $\rho_i L$ time. Hence $L=1+\rho L=C$. Equation (5) gives (2). The intra-visit estimates give convergence of the paths on compact scaled time windows anchored at a cycle start, since visit endpoints converge and the limiting paths are continuous. By (4), convergence in probability of the nonnegative $C_S/S$ to its mean $C$ implies convergence in $L^1$ and uniform integrability. Length biasing these cycles and taking a uniform time within them therefore gives the stated stationary-time interpretation.

### 1.4. Arrival sampling and the waiting law

Anchor at a queue-$i$ visit start and consider arrivals to that queue during the cycle until its next visit start. Their number divided by $S$ converges in probability to $\lambda_i C$ by the primitive bound, and has this mean exactly by mass transport. It is consequently uniformly integrable. Sampling a typical arrival amounts to averaging over all these arrivals with total mass normalized by the expected count, again by mass transport. In particular the scaled arrival position $u$ tends to uniform on $[0,C]$, and events of vanishing cycle probability still have vanishing arrival probability.

For a customer arriving at position $u$, the number of service starts at this queue from the cycle origin up to its turn, divided by $S$, is $\lambda_i(H_i+u)+o_{\mathbb P}(1)$ by FCFS. Each complete cycle supplies $\lambda_i C$ scaled service starts in its first $\rho_i C$ units at rate $1/b_i$. Away from the finitely many positions where $H_i+u$ is a multiple of $C$, the uniform bounds therefore place this customer's service start at
$$
kC+\rho_i(H_i+u-kC)+o_{\mathbb P}(1),
\qquad k=\lfloor(H_i+u)/C\rfloor .
$$
Only a fixed finite number of future cycles is needed, and the excluded neighborhoods have arbitrarily small arrival probability. Subtracting $u$, the limiting wait is $H_i-(1-\rho_i)((H_i+u)\bmod C)$, proving (3).

## 2. Why the Poisson property alone does not suffice

We now exhibit a single fixed discipline for which the Poisson branching hypothesis holds exactly, but the scaled queue length at its own polling epochs does not approach any deterministic value for suitable renewal input.

### 2.1. A deterministic FCFS discipline

There are two queues. Every service lasts one time unit. Both switch-overs have length $S/2$, with $S\to\infty$. Queue 2 is gated. At queue 1 start the visit with one service credit per customer present. Serve the oldest customer while a credit remains, consuming one credit at each service. The following rule may return one credit after a service.

* A credit can be returned only if exactly two queue-1 arrivals occurred during that unit service. Put $a=1-1/\sqrt2$. The **lower** test returns the credit if their time separation is at most $a$; the **upper** test returns it otherwise.
* Use the lower test for the first service of the visit. For all subsequent services of this same visit, use the lower test if there were no queue-1 arrivals during the first service, and the upper test otherwise. Reset at each visit.

There are always enough customers to cover the credits, since each returned credit requires two new arrivals. The rule uses only local information observed by service completions. It is the same rule for every $S$ and every arrival law.

With independent Poisson arrivals, this is a branching-type discipline in the sense used in §2 of the source. Conditional on exactly two arrivals during a service, their times are ordered independent uniforms, and the separation has CDF $2u-u^2$ on $[0,1]$. Thus either test has probability $1/2$ of returning the credit conditional on this count. In particular at each service the triple
$$
(N_1,N_2,J)=(\text{arrival counts to both queues},\ \text{credit returned})
$$
has exactly the same conditional law given the entire past at service start, regardless of which test the history specifies. These triples are iid up to stopping, equivalently a stopped iid sequence. If the gate size is $x$, the visit lasts until the $x$th occurrence of $J=0$. Grouping into runs ending at those successive occurrences, the replacement vector is the sum of $x$ iid vectors with run totals
$$
\left(\sum(N_1-J),\ \sum N_2\right).
$$
Indeed the number of services is $x+\sum J$. This verifies the actual joint replacement law, not just its means. The tests each involve ordinary positive-probability events under Poisson input.

### 2.2. Renewal model and stationarity

Now give queue 1 independent interarrivals with law
$$
3/5+\mathrm{Exp}(1/10),
$$
where the exponential parameter is a rate. Use an independent Poisson input of rate $1/10$ at queue 2. These are continuous nonlattice renewals. Their total load is $5/53+1/10<1/5$. Generate the first stream by a rate-$1/10$ potential Poisson process: after each accepted arrival suppress potential points for $3/5$ units, then accept the next one. This **cooldown** has remaining duration in $[0,3/5]$. The lower test can never return a credit, whereas the upper test returns one whenever two arrivals occur.

Here is a direct existence argument, also valid if either test is used throughout. At queue-1 visit starts record $(x,y,r)$, the two counts and the remaining cooldown. Fresh potential streams drive the next cycle. Denote the cycle time by $T$ and the total of both potential streams by $N(t)$, a rate-$1/5$ Poisson count. Through time $t\wedge T$ service can have been spent on at most the initial and potential customers, hence
$$
t\wedge T\le S+x+y+N(t\wedge T).
$$
Poisson compensation at this bounded stopping time shows $\mathbb E T\le(5/4)(S+x+y)$. All initial customers are served, so the expected sum of counts at the next epoch is at most $\mathbb E N(T)\le(S+x+y)/4$. In particular the embedded empirical laws averaged over consecutive cycles are tight and have uniformly bounded first moments at each fixed $S$. The transition is Feller: at fixed $x,y$ couple two close initial cooldowns using the same potentials. Except for a point between the two release times, of probability tending to zero, the future arrivals agree, and the residual cooldowns agree by the next epoch for $S>1$. Tight subsequential Cesàro limits therefore give stationary embedded laws with finite first moment. The same count drift proves stability of the Poisson version at the same rates, by domination with the same total potential rate.

For clarity these embedded stationary laws give stationary physical systems by the usual cycle occupation construction: concatenate the stationary sequence of cycles, length bias the origin cycle by $T$, and locate time zero uniformly in it. The finite mean just verified makes this a probability law. Invariance under translating the origin follows by integrating along a cycle and canceling the shifted endpoint integrals using stationarity under the next-cycle shift. The driving processes still have independent Poisson laws: in the occupation integral at each deterministic $t$ after the cycle origin the indicator $t<T$ depends only on the past, so the future potential increments have their ordinary independent law. By physical stationarity this identifies the two-sided potential streams. Almost surely there are empty unit intervals of the first stream arbitrarily far in the past, each resetting the cooldown; its accepted points are thus a function of that stream alone. They form the stationary renewal process of the specified law, independent of the second stream.

### 2.3. Macroscopic separation at the next poll

At a stationary queue-1 polling epoch,
$$
\mathbb P(x\ge c_0 S)\longrightarrow1
\tag{7}
$$
for some $c_0>0$. Indeed the preceding switch into queue 1 lasts $S/2$. In each disjoint two-unit interval within it, no potential point of stream 1 in the first unit and exactly one in the second ensures an accepted arrival, independently across such tests and regardless of the initial cooldown. Apply the binomial law of large numbers.

Condition on an initial state with $x\ge c_0 S$. Compare the following events for the first two units of queue-1 service:

* $L$: no potential points of stream 1;
* $U$: exactly one potential point of stream 1, lying in $(3/4,1)$, and none elsewhere in these two units.

Both conditional probabilities are strictly positive constants independent of the state. In $U$ the point is accepted, even starting with maximum cooldown. At time two both cooldowns are zero, both visits have $x-2$ remaining credits, and the later test is respectively lower or upper. Couple all future potential points after time two identically, and use the same second stream throughout. In $L$ the queue-1 visit lasts $x$; in $U$ it lasts $x+\Delta$.

Uniformly as $x\to\infty$, with probability tending to one
$$
\Delta\ge c_1 x
\tag{8}
$$
for some $c_1>0$. Partition the remaining part of the first $x$ services into consecutive two-service blocks, ignoring any remainder. In a block with no stream-1 potential points in the first unit and exactly two in the second, one in the first tenth and one in the last tenth, both are accepted and the upper test returns a credit. The tests of these sufficient events are independent with a common strictly positive probability. The visit cannot end before service $x$, and each returned credit requires an additional service, proving (8).

Let $A_2$ denote the common second arrival count from the initial epoch, and $P_1$ the first potential process after time two. In the lower case the next queue-1 polling time is
$$
T_L=S+x+y+A_2(x+S/2),
$$
since queue 2 is gated. The corresponding upper time is
$$
T_U=T_L+\Delta+A_2(x+S/2+\Delta)-A_2(x+S/2).
$$
With probability tending to one, simultaneously for every integer $d\ge c_1 x$,
$$
A_2(x+S/2+d)-A_2(x+S/2)\le d,
\qquad
P_1((T_L,T_L+2d])\le d/2 .
$$
For each inequality sum the exponentially small Poisson upper tails over $d$. For the second, $T_L$ is determined by the initial state and second stream and is independent of the first potential process after time two. These bounds require no independence of $\Delta$. On this event and (8) we have $T_U-T_L\le2\Delta$. Up to $T_L$ the two accepted first-stream counts differ by exactly the one early extra arrival in $U$. The upper trajectory serves $\Delta$ extra customers at queue 1. Hence the counts at their own next queue-1 polls satisfy
$$
X'_L-X'_U\ge\Delta-1-\Delta/2\ge c_1 x/3
$$
for large $x$.

This coupling of the two conditional laws shows that an interval of scaled width less than $c_0 c_1/3$ cannot contain both outputs except with probability $o(1)$, uniformly in the initial state in (7). Mixing the two alternatives with their actual probabilities, and allowing all other outcomes into the interval, leaves at least $\min(\mathbb P(L),\mathbb P(U))-o(1)$ outside. By (7) and stationarity, for some $\epsilon,\delta>0$ and all sufficiently large $S$,
$$
\sup_{b\in\mathbb R}
 \mathbb P^\circ\big(|X_1/S-b|\le\epsilon\big)\le1-\delta .
$$
Thus even the own-poll statistic singled out in the conjecture's discussion fails to become deterministic. The point of the example is precisely the difference between a Poisson offspring identity and a replacement law that remains valid, at least asymptotically, under renewal input.

## 3. Prior work and scope

Van der Mei’s [1999 large-setup theorem](https://doi.org/10.1239/jap/1032374244) covers Poisson input for gated/exhaustive mixtures. [Olsen (2001)](https://doi.org/10.1017/S026996480115103X) gives related polling-table limits under exhaustive service; [Winands (2007)](https://pure.tue.nl/ws/files/2270207/614431.pdf#page=4) treats Poisson exhaustive systems. [Winands’s 2011 large-setup work](https://link.springer.com/content/pdf/10.1007/s00291-009-0174-7.pdf) treats Poisson branching-type visits; it identifies renewal input as a conjectural extension. [Dorsman, van der Mei and Winands, §4](https://pure.tue.nl/ws/files/3298716/712124.pdf#page=11) derive the large-setup limit of their distributional approximation and distinguish it from a proof for the actual renewal waiting time. [Boon, van der Mei and Winands, §3.5](https://arxiv.org/pdf/1611.02608#page=13) discuss a roving-server extension of earlier setup-limit results, not a proof of the stationary renewal limit here. The positive theorem above concerns the true renewal process at fixed load; the counterexample concerns retention of a Poisson property under changing the input law, not renewal iid replacement itself.

## Reviewed companion from the December campaign

Full cold proof PASS for count-quota binomial gated/exhaustive mixtures, including vanishing/nonconvergent switch proportions. Poll Palm mass transport gives exact cycle/arrival means; separated S-length intervals transfer stationary LLN to endogenous polls. Backward comparison monotone binomial thinning with actual immigration cancels dependence, gives finite O(S) mean backlog by Fatou without prior moments; localized consecutive FCFS marks supply service/arrival LLNs. Affine nonnegative sweep contraction and fixed-point work balance yield deterministic cycles. Actual arrival Palm empirical capacity inversion gives uniform waiting interval, no PASTA. Incumbent R235 gated/exhaustive and local replacement condition already cover general fluid method, but proving count-quota controls satisfy it and explicit scope are useful increments. See [boon-boxma-winands-large-switchovers-renewal](supporting/boon-boxma-winands-large-switchovers-renewal.md).
