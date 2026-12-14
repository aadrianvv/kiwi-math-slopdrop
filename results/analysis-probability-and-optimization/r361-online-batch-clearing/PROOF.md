# An online batch strategy with optimal long-run cost

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Target: D. Aldous, M. Miyazawa and T. Rolski,
[On the stability of a batch clearing system with Poisson arrivals and subadditive service times](https://doi.org/10.1239/jap/1005091027),
*J. Appl. Probab.* 38 (2001), 621–634, [§5, p. 632, (5.1)](https://www.stat.berkeley.edu/~aldous/Papers/me96.pdf#page=12).
The question asks for a simple-to-describe strategy with an absolute cost
ratio in the setting of Corollary 4.1 with **finite mean cost under CLEAR**.
It does not specify a computational budget or require a stationary rule.
The strategy below has a short prescription but can be computationally very
expensive. It uses the input law for integration, not an optimal-policy or
long-run-value oracle. It is not a myopic index.

## 1. Statement and rule

Rescale time to arrival rate one (multiply service times by the original
rate; this leaves time-average cost unchanged). Start empty. Marks are iid,
independent of arrivals. A job of mark $x$ costs $c(x)\in(0,\infty)$ per
time from arrival through completion. At each service decision, serve a
nonempty submultiset $B$ of the waiting jobs, all completing together after
the known time $s(B)\ge0$. If empty, wait for the next arrival. Decisions
are nonanticipating, with memory and randomization allowed. We assume
measurability and $s(\varnothing)=0$, $s(B\cup D)\le s(B)+s(D)$, not
monotonicity. Even zero times cause no explosion, since each service takes
out at least one job. Section 7 also treats the convention allowing
intentional idling.

Write $J(t)$ for total cost up to $t$, and put

$$
g=\inf_\pi\limsup_{t\to\infty}\frac{E J_\pi(t)}t .
$$

**Theorem.** Under the finite-CLEAR hypothesis in (5.1) there is a single
explicit online strategy for which $J(t)/t\to g$ almost surely and in
$L^1$. Also $g$ is the infimum of deterministic almost-sure limsup bounds,
and the infimum of cost/time ratios of integrable repeatable empty-to-empty
cycles. In particular the ratio in (5.1) is one. Except for the trivial
zero-service case $g>0$.

Here is the rule. Use successive cycles starting empty, with integer
scale $n$ tending to infinity sufficiently slowly as specified in §6.

1. Plan for $n$ time units by ordinary finite-horizon expected-cost
   minimization, forgetting residual jobs at the horizon. For finite
   recursion also end the plan at the first decision when at least $n^2$
   jobs have arrived. Within a service, charge actual time up to the
   horizon, whether or not the service completes.
2. Independently draw $U$ uniformly in $[n-n^{7/8},n]$ and $H$ uniformly
   among powers of two in $[n^{5/4},n^{3/2}]$. Run the plan up to $U$,
   but stop **before** a service that would pass $U$ or push the cumulative
   predicted cost above $H$. Stop also at the arrival-count cap. If idle
   at $U$, stop there.
3. At this stop, process the remaining old jobs singly in decreasing
   $c_i/s_i$ order, zero times first. After each singleton serve all
   arrivals during its service as one batch, then all arrivals during that
   batch as one batch, and so on until no fresh jobs remain, before taking
   the next old job. Restart empty.

Here $s_i=s(\{x_i\})$, $c_i=c(x_i)$, and if $A$ is the current population
including those to be processed, $C(A)=\sum_{i\in A}c_i$. A service lasting
$t$ has predicted cost

$$
P(A,t)=tC(A)+\mu t^2/2,\qquad \mu=Ec(X).
\tag{1}
$$

This is its exact conditional mean cost. In the plan, clip $t$ at the
remaining horizon. After a completing service continue from $A\setminus B$
plus independent marked Poisson arrivals over its duration. At an empty
state integrate over the next exponential wait and first mark. Minimize
over the finitely many subsets, breaking ties by arrival indices. Fewer
than $n^2$ births need be retained in any continuation, and at most $n^2$
services need be planned. This specifies the integrations even on a
general mark space; no continuous-state minimizer selection is needed.
All horizons below start at $n\ge256$.

## 2. A cleanup estimate

Let $S=s(\{X\})$ for a fresh mark. Under the source assumptions,

$$
\mu<\infty,\qquad ES^2<\infty,\qquad E[c(X)S]<\infty,\qquad
\lim_{k\to\infty} k^{-1} E s(X_1,\ldots,X_k)<1.
\tag{2}
$$

In fact the source assumes $ES<\infty$ and subcritical Poisson load.
The first three bounds follow by charging just the first singleton
service of a CLEAR busy period: the source's regenerative cycle has
finite mean duration and finite expected cost, and (1) holds by Tonelli.
If $S=0$ a.s., immediate service solves the problem instead. The last
limit exists by subadditivity and equals the source's Poisson load by
conditioning on the Poisson count and using $E s(X_1,\ldots,X_k)\le k ES$.

Hereafter use (2), and write $K$ for finite constants depending on the
input. For a finite state put

$$
F(A)=\sum_i(s_i+s_i^2+c_i s_i)+
 \sum_{i<j}\min(c_i s_j,c_j s_i).
\tag{3}
$$

The cleanup in step 3 has conditional expected **duration plus cost**
at most $K F(A)$.

To prove this, consider clearing iid fresh batches until empty. From
count $m$ the next count $M'$ is mixed Poisson with parameter
$V_m=s(X_1,\ldots,X_m)$. The marks of that next batch are again iid,
independently of its count and the past leading to that count. For
$r=1,2$ and some $q_r<1$ we have

$$
E[(M')^r\mid m]\le q_r m^r+K .
$$

Indeed partition into independent blocks of a fixed size $b$ with
$E V_b<b$ and a remainder. The sum of block durations has mean at most
$m E V_b/b+O(1)$ and variance $O(m+1)$ by (2). Use subadditivity and
the two Poisson moments. For the process stopped at zero this implies
$E_m\sum_j M_j^r\le K m^r$ for each $r$. Explicitly choose a finite
initial range of positive counts outside which the drift is at most
$-\delta m^r$. Each visit inside has probability at least
$\min E e^{-V_m}>0$ there to go directly to zero, so its expected visit
count is bounded by the reciprocal. Sum the drift inequality up to
bounded times and pass to the limit. All constants here can be taken from
the block moments and finite-range bounds.

Expected duration at count $m$ is $O(m)$ and expected cost $O(m^2)$
by (1), $V_m\le\sum_i s_i$, and (2). Thus a singleton of length $s_i$
together with all its fresh clearance has mean duration at most $K s_i$
and mean cost **excluding old jobs** at most $K(s_i+s_i^2)$: the first
fresh count is Poisson of mean $s_i$. The old jobs are charged until
their own singleton completes. Even charging through its fresh clearance
gives at most $K\sum_i c_i\sum_{j\preceq i}s_j$ in expectation, where
$\preceq$ is the chosen order. Each pair contributes its smaller cross
product, proving (3).

In particular CLEAR itself, repeated from empty, has integrable cycles.
Its expected cost on an interval of length $t$ started empty is $O(1+t)$:
at most one cycle plus the number of arrivals can start, and the event
of starting a given cycle is independent of its future reward.

## 3. Two terminal-state estimates

For any online prefix of length at most $n$ from empty write $A_v$ for
its unfinished jobs, including those being served, and set
$Y_v=\sum_{i\in A_v}\min(c_i,1)$. At stopping instants use the state
at which the controller acts, including a triggering arrival. Suppose
expected integrated cost on the prefix is $O(n)$.

**Small bounded-mark population suffices.** At its terminal state $A$,

$$
E Y(A)^2=o(n)\quad\Longrightarrow\quad E F(A)=o(n).
\tag{4}
$$

For $m$ fixed call jobs good if $s_i\le m$ and $1/m\le c_i\le m$,
and bad otherwise. The contribution in (3) on good jobs alone is
$O_m(Y+Y^2)$. The expected diagonal sum on bad jobs is at most
$n E[(S+S^2+cS)1_{\rm bad}]$. For each pair of bad jobs still present,
charge $c_i s_j$ at the later arrival $j$, with $i$ the earlier one.
By the marked Poisson compensator its expectation summed over such pairs
is at most $E[S1_{\rm bad}]$ times expected integrated cost up to the
stop. The bound includes a possible stopping arrival, by using the
predictable indicator of the interval through the stopping time.

Mixed pairs cost no additional order: the kernel
$\min(c_i s_j,c_j s_i)$ is the inner product in $L^2(0,\infty)$ of
$u_i(v)=s_i1_{\{v s_i<c_i\}}$ and $u_j(v)$. The zero-length case gives
the zero function. Thus the sum of mixed pairs is bounded by half the
sum of the two squared norms of the within-class vector sums. These
squares include only diagonals and twice within-class pair sums.
Take $n\to\infty$ and then $m\to\infty$ to prove (4). This step does
not assume any lower bound on $c$.

**Maximal population.** With $D_n=\sup_{v\le n}|N(v)-v|$ for the
arrival count and $J$ the prefix's actual cost,

$$
\sup_v Y_v^2\le 8J+64D_n^2,\qquad E D_n^4=O(n^2).
\tag{5}
$$

Indeed if $Y_v=y>8D_n$, then $v\ge y/4$ and at most $y/2$ arrivals
occurred in the previous $y/4$ time, so $Y\ge y/2$ throughout that
interval. The moment estimate is Doob's inequality and the fourth
central moment of Poisson$(n)$.


## 4. Converting a finite plan into a cycle

We use a simple estimate on prediction errors. Suppose services in a
prefix (including any final horizon-clipped one) are accepted with their
lengths known at the start, each length bounded by $b_n=o(n)$, and
$E\sum t_i^2=O(n)$. Then

$$
E|J-\Pi|=o(n),
\tag{6}
$$

where $\Pi$ is the sum of predictions (1), including also the exact
charges for any time spent idle. Indeed the only differences come from
the compensated costs of arrivals during each service with weight the
remaining service time. For $c$ truncated at $m$ the martingale has
second moment at most $m^2 E\sum t_i^3/3=O_m(b_n n)$. The expected
absolute contribution of the tail is at most
$E[c1_{\{c>m\}}] E\sum t_i^2$. First let $n$ and then $m$ grow. The
argument uses predictable weights: there is no conditioning on how long
the controlled prefix ultimately lasts.

Write $a_n$ for the minimum in step 1. It is $O(n)$ by CLEAR, and
$a_n\le E J_\pi(n)$ for every comparator (the free early termination
can only help). On a full virtual run of the plan to time $n$ or the
count cap let $P_*$ be the sum of all predictions. Then $E P_*=a_n$.
First impose just the budget stop, not $U$, and call this virtual
prefix's ending time $L$, its total prediction $\Pi$, and its actual
cost $J$. Thus

$$
\Pi\le\min(H,P_*),\qquad E J=E\Pi\le a_n .
$$

At the natural horizon this accounting may include a clipped service;
it is only virtual. Accepted durations are at most
$(2H/\mu)^{1/2}=O(n^{3/4})$, and $E\sum t_i^2=O(n)$. Hence (6) applies.

Let $E_n$ be the event that the budget or count cap intervenes before
$n$. It is contained in $\{P_*>H\}\cup\{N(n)\ge n^2\}$. In particular
$\Pr(E_n)=o(1)$ and

$$
E[H1_{E_n}]=o(n).
\tag{7}
$$

For the first event, condition on $P_*$ and sum the dyadic numbers
below it: their sum is at most $2P_*$ and the number of possible
thresholds is of order $\log n$. For the other event use the Poisson
tail. By (5)–(7) and Cauchy–Schwarz,

$$
E[1_{E_n}\sup_{v\le L}Y_v^2]=o(n).
\tag{8}
$$

Include the actual state at the stopping decision in the supremum.

Now impose $U$, independently of the virtual run. Put $Y_U=0$ if
$U>L$. Otherwise, if a service crosses $U$, the physical controller
stops at its start and the old population there is a subset of the
virtual unfinished population at $U$. In idle time it stops at $U$.
The earlier budget/count stop, if already reached, is covered by (8).
Moreover $E Y_U\le a_n/n^{7/8}=O(n^{1/8})$. Let $B=n^{13/16}$.
Below $B$, the expected square is at most $B E Y_U=o(n)$. On
$\{Y_U>B\}$, (5) gives

$$
Y_U^2\le 8H+8|J-\Pi|+64D_n^2 .
$$

Since $B^2\gg n^{3/2}\ge H$, the first term can be absorbed into the
left side for large $n$. The event has probability $o(1)$, so (5) and
(6) give expected square $o(n)$ there also. This proves the premise of
(4) for the actual terminal population. Its integrated cost so far is
bounded by the virtual one. Thus expected cleanup duration and cost are
both $o(n)$.

The actual controlled prefix lasts at least $U-O(n^{3/4})$ outside
$E_n$: the one service that could straddle $U$ has at most that much
time even after clipping to $n$ on the virtual run. Denote the full
physical cycle duration and cost by $T_n,R_n$. We have shown

$$
E T_n=n+o(n),\qquad E R_n\le a_n+o(n).
\tag{9}
$$

Repeating any fixed integrable cycle of positive mean duration yields
its ratio by the renewal reward theorem, both in time-average expectation
and almost surely. For the expectation version one may sum through the
straddling cycle by Wald's argument; its mean reward is $o(t)$ by
truncating each reward at a fixed level and using $O(1+t)$ expected
cycles started. Each cycle constructed here begins with at least the
minimum of an independent exponential wait and one unit of time.
Consequently

$$
g\le\liminf_n\frac{E R_n}{E T_n}\le
\liminf_n a_n/n\le\limsup_n a_n/n\le g .
\tag{10}
$$

In fact (9)–(10) give $E R_n/E T_n\to g$. Neither the algorithm nor
the proof requires knowing the speed of this convergence.

## 5. Comparison with pathwise competitors

This step avoids assuming uniform integrability of an arbitrary
competitor. Suppose $\limsup J_\pi(t)/t\le h$ almost surely. Run the
competitor virtually to $n$ but stop just before the first service
that would push cumulative predictions (with clipping at $n$) above
$M n$, where $M=8(h+1)$. Write $\Pi,J$ for predicted and actual cost
of the accepted prefix. Then $\Pi\le M n$, lengths are $O(\sqrt n)$,
$E\sum t_i^2=O(n)$, and (6) holds. Since $J\le J_\pi(n)$,
$\limsup E\Pi/n\le h$ by boundedness of $\Pi/n$ and convergence in
probability of the normalized prediction error.

The rejection probability tends to zero. Except on a set of probability
$o(1)$, $\Pi\le 2(h+1)n$ and $J_\pi(n)\le(h+1)n$. A rejected prediction
would then exceed $6(h+1)n$. Either the old population alone costs
more than $2(h+1)n$, or the predicted new-arrival charge exceeds
$4(h+1)n$. In the latter case the proposed, possibly clipped, duration
is at least a constant times $\sqrt n$. Conditionally at the first
rejection, the actual new-arrival charge over this proposed interval
divided by $\mu t^2/2$ tends to one in probability uniformly over such
$t$: this is the Poisson law of large numbers integrated in time, or
the truncation argument of (6) on a single interval. The proposed
interval is realized under the original strategy, giving the
contradiction off an event of probability $o(1)$.

At a rejection state (take the empty set on no rejection), (5), (6),
the bound $\Pi\le M n$ and the vanishing rejection probability imply
$E Y^2=o(n)$. The charging proof of (4) still applies: on rejection use
the actual prefix, and on nonrejection no terminal jobs are charged.
Thus at rejection we can switch to cleanup and then run CLEAR to $n$,
incurring expected extra cost $o(n)$ by (3) and the CLEAR bound in
§2. If the last service passes $n$ without rejection, simply continue
it. This gives an admissible competitor over $[0,n]$ with expected
cost at most $E\Pi+o(n)$, so (10) gives $g\le h$.

For positivity, unless $S=0$ a.s., take $\tau>0$ with
$p=\Pr(S\ge\tau,c\ge\tau)>0$. For small $d<\tau$ the rate of such
arrivals isolated by gaps of at least $2d$ on both sides is
$p e^{-4d}>p/2$. If an isolated job finishes within $d$, its service
cannot be a singleton and consumes a distinct earlier helper which
waited at least $d$; two isolated jobs finishing this quickly cannot
use the same batch. Otherwise the job itself waits at least $d$.
To avoid double counting, a charged job can account for at most two
isolated jobs (itself and one it helps). Choose $b>0$ with
$\Pr(c<b)<p/8$. Using isolated arrivals before $t-d$ and the ordinary
Poisson strong law for marked gaps, at least $(p/8-o(1))t$ distinct
jobs have incurred charge at least $bd$ by $t$. This argument does
not need monotonicity of service times.


## 6. One online strategy, not just a sequence of ratios

Number cycles by $j=1,2,\ldots$. Set $J_{256}=1$. For each successive
$n$ choose a larger integer $J_n$ so that for $Z_n=T_n+R_n$,

$$
E[Z_n\min(1,Z_n/J_n)]\le 2^{-n}.
\tag{11}
$$

Use scale $n$ on cycle indices $J_n\le j<J_{n+1}$. This is a tail
calibration, not an optimality test. It exists by integrability. A
finite-integration version is given below. Independent Poisson restart
and fresh random bits give independent cycles. Denote the actual duration
and cost on cycle $j$ by $D_j,W_j$ and their sum by $X_j$.

For a fixed $Z$ of the scale in question, summing over $j\ge J_n$,
the sum of $\Pr(Z>j)$ and the sum of
$E[Z^2 1_{\{Z\le j\}}]/j^2$ are each bounded by a constant times the
left side of (11). This follows by summing first at fixed $Z$.
Consequently $X_j/j\to0$ a.s. (use the same estimate with any fixed
positive multiple of $j$) and
$E[X_j1_{\{X_j>\delta j\}}]\to0$ for every $\delta>0$. Truncate each
cycle at $X_j\le j$. Kolmogorov's convergence theorem and Kronecker's
lemma, then removal of the truncation by Borel–Cantelli and the
expectation bound, give

$$
\sum_{j\le k}(D_j-E D_j)=o(k),\qquad
\sum_{j\le k}(W_j-E W_j)=o(k)\qquad\text{a.s.}
$$

Mean durations are bounded below by a positive constant. By (10) the
ratio of the two cumulative means tends to $g$ (cost divided by time);
the incomplete cycle is negligible. This proves almost sure convergence.

Let $\nu$ be the first cycle ending after $t$. Then $E\nu=O(1+t)$ by
the independent lower bounds $\min(1,\operatorname{Exp}(1))$ on cycle
lengths (or Wald applied at $\nu\wedge k$). Moreover

$$
E X_\nu\le \delta E\nu+
\sum_j\Pr(\nu\ge j)\,E[X_j1_{\{X_j>\delta j\}}]=o(t)
$$

in the sense of first dividing by $t$, taking limsup and then letting
$\delta\downarrow0$. Here $\{\nu\ge j\}$ is independent of cycle $j$.
Thus summing mean durations with weights $\Pr(\nu\ge j)$ gives $t+o(t)$
and by (10) summing costs gives $gt+o(t)$. Removing the last cycle costs
$o(t)$ in expectation. Almost sure convergence and convergence of means
of nonnegative variables give $L^1$ convergence.

Randomness need not be supplied externally: an initial independent
exponential idle wait can be transformed into a uniform variable and
its binary digits split into fresh seeds; first finish one ordinary
CLEAR busy period. This integrable initial segment does not affect the
limits. For means no independence between its length and the seed is
needed: if the segment lasts at most $\delta t$, subsequent costs are
sandwiched between the same seeded run at $(1-\delta)t$ and at $t$.
On the complement, negligible probability and uniform integrability of
the seeded run's normalized costs handle the missing lower bound.
Then let $\delta\downarrow0$.

**Calibrating with finite integrals.** Here are details so that (11)
does not require a long-run analysis oracle. As in the planning recursion
we allow integration with respect to the supplied mark law and real
arithmetic. No computability assertion about an arbitrary measurable
input or efficiency bound is implicit.

Generate a Poisson window of length $n$ with $M$ jobs, total cost rate
$C$, and marks as in the input. For each of these jobs independently
given the window, simulate its singleton and fresh clearance as in §2,
with duration $d_i$ and fresh-only cost $r_i$. Then $Z_n$ is dominated
under a coupling by

$$
Z^+=n(1+C)+(1+C)\sum_{i\le M}d_i+\sum_{i\le M}r_i .
$$

Indeed complete the planning window with unused independent arrivals
after the physical stop, and use the fresh copies for whichever jobs
remain. Conditional on $M$, $E Z^+\le K[n(1+M)+M+M^2]$ by (2)–(3).
Thus one can discard $M>k$ with a vanishing explicit Poisson-tail
error. For each remaining job truncate after $k$ fresh generations or
at the first fresh count above $k$, whichever comes first. At a cut
with fresh count $m$ not yet served and marks not examined, the
conditional missing contribution is bounded by

$$
K\big((1+C)m+m^2\big)
$$

by the two count drifts of §2. If a count is too large to integrate
the arrivals' own cost in the preceding service, omit that charge too,
adding its conditional mean $\mu m t/2$ for the service length $t$.
All tail integrations in these bounds over the first discarded count
are just Poisson moments. The expected error tends to zero: per initial
job the expected sum over all fresh generations of the displayed bound
is at most $K[(1+C)s_i+s_i+s_i^2]$, summable in expectation over the
window. The omitted preceding charges are likewise dominated by the
integrable sum of fresh costs. Apply dominated convergence, as all
clearances are finite a.s. Hence finite cutoffs can be increased until
the mean missing amount is below $2^{-n-3}$. Now increase $J_n$ until
(11) for the retained majorant is below $2^{-n-1}$. The function
$z\min(1,z/J_n)$ on nonnegative $z$ is increasing and 2-Lipschitz, so
this suffices. This prescription only uses finite-dimensional integrals
and terminating searches. The needed constants can be obtained from the
block and drift inequalities of §2, by increasing the block size until
its strict mean inequality holds.

## 7. Variants and scope

**Idling.** The source describes selecting the next batch on completing
a service. If instead voluntary idling with waiting jobs is allowed,
use the same convention for the comparator and the rule. Add the option
to idle until the earlier of the next arrival and $n^{-3}$ time units;
stop at the horizon, $U$, or a budget hit even inside an idle interval.
Idle cost accrues exactly at the current rate until the next arrival,
so it is counted continuously, not predicted at a guessed departure.
There are at most $O(n^4+n^2)$ actions in the planning recursion. If an
idle interval hits the budget use $\{P_*\ge H\}$ in (7), unchanged in
its estimate. The prefix comparison in §5 stops at a budget hit during
idle time as well, which is already negligible by (6) and
$\Pi=M n$ there.

For completeness, the grid changes the comparator inequality to
$a_n\le E J_\pi(n)+o(n)$ uniformly over all idling policies. Simulate
the actual continuous-time policy on a virtual clock with the same
arrival data, keeping its exact batch order. When physically free at a
grid or arrival decision, run the simulation up to the current time
or the next unexecuted virtual service start, whichever is earlier.
If a service start is available, take that batch; otherwise take a
grid wait (if empty one may wait to the next arrival). No future data
are needed. By induction the delay of the $k$th service, if it starts
virtually by $n$, is at most $k n^{-3}$: the physical server is either
still occupied by a delayed predecessor, or finds the start after at
most one grid step. The physical horizon and free count cutoff can
only reduce the resulting charges. Extra cost is at most
$n^{-3}N(n)\sum_{i\le N(n)}c_i$ in expectation (in fact this bounds
the pathwise increase), of mean $O(n^{-1})$. Thus (10) and the theorem
hold with intentional idling too.

**Stationary readings.** The main comparison starts empty, as does the
source process. Each fixed-scale repeatable cycle also gives a stationary
regenerative version with the same mean. For nonidling stationary
competitors with finite populations and finite residuals, empty has
positive probability: a sufficiently long arrival-free interval clears
every fixed finite state, since only finitely many subset durations
occur. Conditioning on empty gives a start from empty with a sampled
past and independent future arrivals. For an ergodic law its almost
sure average is unchanged, so §5 applies. For a nonergodic law one may
first restrict to the shift-invariant event on which the average is
at most its mean plus $\epsilon$. This event is measurable in the past
by the backward ergodic theorem, and the same no-arrival argument
gives positive probability of empty there. Thus no such stationary
law has smaller mean.

**Relation to the later question.** Aldous's
[2009 Bacon and eggs formulation](https://www.stat.berkeley.edu/~aldous/Research/OP/bacon.html)
additionally imposes strict monotonicity/subadditivity but supposes only
that the optimal cost is finite. Under the nonidling *stationary*
interpretation, existence of a finite-cost stationary law with finite
populations already implies (2). Indeed let $p>0$ be its empty probability.
Singleton services initiated on empty arrivals start at rate $p$, with
fresh marks. Charging only their first $s$ units for services with
$s\le m$ gives mean cost rate at least
$p E[(cS+\mu S^2/2)1_{\{S\le m\}}]$ (count starts up to time $t-m$
and let $t\to\infty$). This yields the moment bounds. By monotonicity
and subadditivity the service time of all arrivals by $t$ is at most
the busy time in $[0,t]$ plus the total duration of any batch in service
at time zero and the sum of singleton durations of those arrivals still
unfinished at $t$. The possible initial correction is finite almost
surely and negligible after division by $t$. The latter divided by $t$ tends to
zero in probability by stationary finiteness, and is uniformly integrable
for $t\ge1$ by the arrival second moment. Hence the load is at most
$1-p<1$. This verifies the extension under that stationary hypothesis.
The proof does **not** substitute mere finiteness of an unrestricted,
possibly nonstationary optimum for (2). The explicit strategy itself is
time-inhomogeneous and not a polynomial-time or bounded-memory rule.
