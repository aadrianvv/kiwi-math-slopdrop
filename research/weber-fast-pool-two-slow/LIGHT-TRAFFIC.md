# Light traffic: splitting all the slower-processor status bits

**Proposed companion proof.** Use the common-buffer model of [Weber (1993)](https://www.statslab.cam.ac.uk/~rrw1/publications/Weber%201993%20On%20a%20conjecture%20about%20assigning%20jobs%20to%20processors%20of%20different%20speeds.pdf). His Table II exhibits dependence of a decision on one slower processor; §IV gives a heuristic involving a completion followed by arrivals. We give a family in which arbitrarily many slower-status bits matter, and quantify a hierarchy of powers of the arrival rate. We also record the simpler light-traffic consequence of the classical clearing rule (Weber, p. 166, (1), crediting Agrawala et al.). This is **not** a general-load solution to Weber's conjectures. We use the uniformization, deletion and eventual-filling arguments of [the main proof, §2](PROOF.md), not its two-extra-processor theorem.

**Prior scope.** For two servers see M. I. Reiman, [*Optimal Control of a Heterogeneous Two Server Queue in Light Traffic*](https://www.nokia.com/bell-labs/publications-and-media/publications/optimal-control-of-a-heterogeneous-two-server-queue-in-light-traffic-0/) ([CISS 1990, pp. 497–500, item 27](https://9p.io/who/marty/pub.html)). For arbitrary server count see Z. Rosberg and A. M. Makowski, [*Optimal Routing to Parallel Heterogeneous Servers—Small Arrival Rates*, IEEE TAC 35 (1990), pp. 789–796, especially p. 790 and Corollary 3.2](https://user.eng.umd.edu/~armand/documents/1986-1990/Optimal%20routing%20to%20parallel%20heterogeneous%20servers-1990.pdf#page=2). Their small-arrival-rate result fixes the service rates and gives the clearing decisions away from integer ties. We include the fixed-list assertion for context and the local uniform analysis, **not** as a new result. Our target is the splitting at a clearing tie when a service rate varies *with* the arrival rate: the distinct switching curves and the powers in (2).

## 1. Statements

Use long-run mean population, equivalently stationary mean sojourn time. For **every fixed finite list** of positive processor rates, a fastest-first policy with a queue threshold for each busy set is optimal for all sufficiently small positive Poisson arrival rates $\lambda$. The more detailed result is as follows.

Fix $f,q,m\ge1$, $r>0$, $R=fr$, $a_*=R/(f+q)$. Use rates
$$
 \underbrace{r,\ldots,r}_{f},\quad a,\quad b_1>b_2>\cdots>b_m>0
$$
with $a$ near $a_*$ and $b_1<a_*$. Put
$$
 T_j=R+a_*+\sum_{h<j}b_h,\qquad
 Q_j=\left\lceil T_j/b_j-(f+j)\right\rceil .
$$
Assume those ceiling arguments are nonintegral and $q<Q_1<\cdots<Q_m$. These conditions are possible: recursively take $b_j=T_j/(f+q+2j-1/2)$, giving $Q_j=q+j$.

Consider the decision when the fastest pool is busy, processor $a$ is idle, $q$ jobs wait, and exactly the subset $S\subseteq\{1,\ldots,m\}$ of the $b$ processors is busy. For all small $\lambda>0$, in a fixed neighborhood of $a_*$ there is a unique switching rate $a_S(\lambda)$: waiting is strictly optimal below it, starting $a$ is strictly optimal above it, and both minimize at equality. All $2^m$ switching rates are **distinct**, with
$$
 a_S(\lambda)=a_*-\frac{q}{(f+q)^2}\lambda+O(\lambda^2).
 \tag{1}
$$
If $S,S'$ first differ at $j$ (read faster bits first), $j\notin S$, $j\in S'$, then
$$
 a_S(\lambda)-a_{S'}(\lambda)
 =\Theta\!\left(\lambda^{\,Q_j-q+j-|S\cap\{1,\ldots,j-1\}|}\right)>0 .
 \tag{2}
$$
Constants may depend on the fixed list. For example, between the largest and second-largest switches, the optimal test at this queue length is **any slower processor busy**. Each individual bit can change the decision in this one fixed system. The exponential count concerns switching rates as $a$ varies, not the number of different integer queue cutoffs in a single system.

## 2. Average equations near zero

At each potential tick (arrivals and individual processor clocks), let $V$ be the preassignment bias, $U$ the cost of waiting one tick, $g$ the mean population and $\Theta$ the sum of all clock rates, including $\lambda$. For state $z$ with population $n(z)$ and tick updates $z_e$,
$$
 \Theta U(z)=n(z)-g+\sum_e \rho_e V(z_e),\quad
 V(z)=\min_{z'\text{ after starts}} U(z'),\quad V(\emptyset)=0 .
 \tag{3}
$$
Here $\rho_e$ is the rate of the tick and a clock at an idle processor leaves the state fixed. These equations follow, for example, by vanishing discount. We spell out the regularity used below to avoid differentiating an arbitrary optimal policy at a tie.

Work on a sufficiently small compact rate box at zero arrivals, with all service rates bounded below and $\lambda$ smaller than the total service rate $T$ by a fixed margin. The eventual strict filling argument of the main proof applies to any fixed number $M$ of processors (replace $f+2$ throughout that argument by $M$, so the exceptional probability is at most $(1-\mu_i/\Theta)^{n-M}$), uniformly on this box and down to zero discount. In particular its bounded-state comparison is uniform, since the work-conserving drift and the probability of a bounded draining run are uniform. Hence above a fixed level $N$ all processors are used. Take this auxiliary truncation level as large as necessary (it is unrelated to the prefix target $N$ in §5). The discounted values relative to empty are bounded at each finite state by deletion and draining. Discount times the empty value is bounded by the work-conserving policy (uniform exponential population drift outside a bounded set). A subsequential limit gives (3) at each state, with the tail of at most quadratic growth by the same draining comparison. At all high states it is strictly suboptimal to leave a processor idle when work is available, by the uniform strict estimate in the main proof.

There are finitely many possible stationary selectors below $N$; choose those filling the fastest pool and using fastest-first prefixes, as permitted by the ordering argument. For any fixed such policy filling all processors above $N$, the normalized policy equations have a unique solution of at most quadratic growth. Indeed above $N$ the value is common at a given population, and its difference at $n$ from the value at $n-1$, for $n>N+1$, is
$$
 \frac{n-g}{T-\lambda}+\frac{\lambda}{(T-\lambda)^2}.
$$
This solves the scalar birth–death equation; polynomial growth removes the exponentially increasing solution when $\lambda>0$, and the formula also holds at zero. Thus the system reduces to finitely many linear equations: keep all states through $N+1$, eliminating larger states by this difference formula. Uniqueness follows also by draining to the empty state: the difference of two solutions evaluated over an empty-to-empty cycle first determines the common $g$, then evaluation until first empty determines the normalized values. These stopped expectations are justified by exponential tails from negative drift outside a finite set and uniformly positive draining probability on bounded sets (or truncate at deterministic time and use the uniform exponential moment bound). This includes zero arrivals, with an empty self-transition. The finite normalized system is square and nonsingular, so these candidate functions on any fixed finite set are rational in the rates, regular near the base point.

All stationary selectors just described are positive recurrent on the class containing empty, reached from every initial state. The usual verification follows immediately by summing (3), or by vanishing discount as in the main proof. The optimal normalized equations with the stated tail and ordering have a unique solution: compare two solutions by using a minimizing selector for one in the inequalities for the other, first on an empty-to-empty cycle, then until hitting empty, and reverse the roles. Thus the optimal values are continuous selections from the finitely many candidate solutions: limits solve (3) and agree by uniqueness. In particular they are locally Lipschitz, and on segments in one parameter they are piecewise rational with finitely many pieces (identically equal branches can be treated as one). This discussion needs only the fastest-first ordering and the uniform tail, **not** a threshold hypothesis.

## 3. Clearing and the remaining decisions

At zero arrivals let the fastest idle processor have rate $c$, with $p$ predecessors of aggregate rate $P$ already busy, and let $k\ge1$ wait. The clearing rule starts this processor for $p+k>P/c$, waits for $p+k<P/c$, and allows both at equality. Here ties of rates may be consistently ordered. The real cutoffs $P/c-p$ do not decrease along the processor list.

For clarity we justify strictness, by induction on population. One may use the fastest available whenever making a start, so consider the comparison with starting that processor. If the maximum rate is available, use it (a strict improvement over waiting by the population deletion bound in (3)); otherwise $p\ge1$. At zero arrivals one may compare waiting through a real completion instead of through a tick: an idle self-loop has identical continuation, so it does not change the sign of the comparison.

Write $P_h$ for the sum of the first $h$ rates. For the first $p$ processors, all initially busy, with no others available, the marginal clearing cost of $k$ rather than $k-1$ waiting is
$$
 M_p(k)=\min_{1\le h\le p}(h+k)/P_h .
$$
To see this in the induction, take $h$ to include those predecessors for which $k$ strictly exceeds the clearing cutoff. Initial jobs on the remaining processors contribute just their own residual costs in both problems: following a completion the smaller-population rule allows these processors to be left unused, since the queue cannot increase. With the first $h$ busy the first completion on that prefix is followed by replacement (all these cutoffs are strictly exceeded at $k$). This gives the increment $(h+k)/P_h$. The minimum formula follows since adjoining the next processor reduces the displayed ratio exactly when its cutoff is strictly exceeded. This argument for the all-busy increment uses the rule only at lower populations after releases, and also applies if still slower incumbent jobs outside the prefix are simply never reused.

If $k\le P/c-p$, the waiting cost is therefore the clearing cost on the first $p$ plus the residual costs of already busy slower jobs. Indeed the candidate cannot become more attractive after a completion: the smaller-population rule can leave it and all slower processors unused throughout, even if some predecessor is then also left idle. Starting the candidate replaces $M_p(k)$ by $1/c$; after that start there is no further advantageous start on a slower processor since $k-1$ is strictly below the subsequent cutoffs. This last assertion may also be seen by restricting the same comparison to the remaining $k-1$ queued jobs, with the new incumbent unable to give any later benefit at that smaller queue. More formally one can order this induction within each population by *increasing* number waiting, so post-start states are already covered. The sign follows from the formula for $M_p(k)$: it is at most $(p+k)/P$, with equality when $k=P/c-p$.

At the first integer $k>P/c-p$ if $k-1<P/c-p$, all predecessors would be replaced at the first predecessor completion. Starting the candidate leads to the pre-existing faster pool with $k-1$ waiting, plus the candidate's residual cost; none of the still slower processors is then reused. Waiting instead gives a strictly higher cost. In the first-real-event equation the predecessor contribution to the waiting excess, including holding cost of the $p+k$ jobs and before division by total busy rate, is $p+k-P/c$; slower residual costs cancel, since their completion would lead to the smaller-population problem at the same $k$, where the candidate is started.

Finally, if $k-1\ge P/c-p$, then waiting for a real completion would be followed by an optimal immediate start of the candidate whether the completion was among predecessors or lower down (at equality choose to start). If $k=1$ and the common maximum rate is available, just use fastest filling. Otherwise one can reserve the corresponding waiting job and start it now, improving its cost strictly and leaving all other jobs' post-completion choices feasible: couple its service duration to that of the deferred start and, if it finishes early, ignore the freed capacity until the deferred service would have ended. This proves the rule; at zero arrivals waiting literally forever is not optimal with work outstanding. The argument is the usual clearing comparison; lower jobs already in service contribute their own residual times.

Consequently at a fixed rate list all strict starting-versus-waiting decisions persist for small positive $\lambda$ by continuity of (3) and the uniform tail. For a fixed busy set there is at most one integer where equality is possible, so any consistent fastest-first minimizing selector (reapplying after a start) gives a threshold. This proves the first assertion. In the parameter family of §1 the same reasoning leaves only the stated decisions at $k=q$ for processor $a$ undecided, uniformly for small $\lambda$ and $a$ close to $a_*$. All uses below of strict clearing actions away from that tie refer to this neighborhood.

## 4. Comparing the switching tests

Now specialize to §1. For status $S$ let $z_S$ be the stated tie state with $q$ waiting. Let $P_S$ be the value after starting $a$ immediately, $F_S=P_S-U(z_S)$ and $D_S=P_S-V(z_S)=(F_S)_+$. Thus positive $F_S$ means strictly wait. If $q-1$ jobs wait instead, with the same processors busy, denote the preassignment value by $L_S$. At the tie state $z_S$ let $I_S$ be the total idle rate. Equation (3) gives
$$
\begin{aligned}
 \Theta F_S-I_S(F_S)_+
 &=R(P_S-L_S)-(f+q)+g
   +\lambda(P_S-V(z_S^+))\\
 &\quad+\sum_{j\in S} b_j(P_S-P_{S-j}-1/b_j)
       +\sum_{j\in S} b_j(F_{S-j})_+ ,
\end{aligned}
\tag{4}
$$
where $z_S^+$ has one more waiting job, and $S-j$ removes $j$. Indeed a fastest completion is followed by fastest replacement.

Except for the final sum on the right, the expression in (4) has the form
$$
 R/a-(f+q)+O(\lambda)
$$
where the remainder is also Lipschitz in $a$ with constant $O(\lambda)$, uniformly near $a_*$. To verify the derivative assertion, on every candidate policy branch that can occur near the base point, put $\lambda=0$ in its policy equations while varying $a$ nearby. Then $g=0$, $P_S-L_S=1/a$ and $P_S-P_{S-j}=1/b_j$ identically. Indeed both post-start and reduced-queue states have only $q-1$ waiting, hence use no further slower starts along their clearing paths. All these decisions away from a tie are fixed in the neighborhood. The remaining arrival term already has a factor $\lambda$. Regularity of the finite rational branches proves both bounds on each piece, and continuity gives the global Lipschitz bound across pieces.

It follows inductively in $|S|$ that every $F_S$ is strictly decreasing in $a$, with the magnitude of its decrease bounded above and below by positive constants times the parameter increment. For details, in taking the difference between two $a$'s, the left side has a slope coefficient in $F_S$ between $\Theta-I_S$ and $\Theta$, and error from changing the coefficients bounded by $O(|F_S|)$ times the parameter increment. All $F_S$ tend to zero at the base point, $\Theta-I_S\ge R$, and the derivative of $R/a$ is bounded away from zero. The final sum only reinforces decrease by induction. This proves the assertion after shrinking the neighborhood. Thus the roots exist uniquely (use opposite signs at fixed nearby endpoints), with $a_S=a_*+O(\lambda)$.

## 5. A killed comparison

Fix $j$ and keep all statuses except $j$ the same. Call processors preceding $j$ in speed order the prefix, including the fastest pool and $a$. For a state $z$ with $j$ idle, let $z[j]$ be the state obtained by adding one busy job there, leaving the queue and all other statuses unchanged. Define
$$
 \ell(z)=V(z[j])-V(z)-1/b_j,\quad
 n=\#\{\text{busy prefix processors}\}+\#\{\text{waiting jobs}\},\quad N=f+j+Q_j .
$$
The number $n$ ignores incumbents slower than $j$. We need only $n\le N$, a finite set. All asymptotics below are as $\lambda\downarrow0$, $a\to a_*$.

At $n=N$ the limit of $\ell$ is
$$
 c_j=\frac{N-T_j/b_j}{T_j+b_j}>0 .
 \tag{5}
$$
Indeed, in the clearing problem all prefix processors are filled before this comparison, leaving $Q_j$ waiting. When idle, $j$ starts, leaving $Q_j-1$ waiting; it will not be reused. When initially busy, its own residual cost is subtracted in $\ell$. Until it or a prefix processor finishes there is no further start ($Q_{j+1}>Q_j$ if there is a successor). If $j$ finishes first the waiting job can now start on it; if the prefix completes first, replacement leaves $Q_j-1$ waiting and no need for $j$. Thus the first-event comparison is $(T_j+b_j)c_j=N-T_j/b_j$. Slower incumbents make no difference. This proves (5) by continuity.

At $n<N$ the optimal choices on both sides can be restricted to the **same** list of prefix actions, with no new start at or below $j$. This follows by fastest ordering and the strict clearing cutoffs. For each such action, write $z'$ for the status just after it. The difference of the two post-action costs, less $1/b_j$, equals
$$
 \frac{1}{\Theta}\sum_{e\ne j}\rho_e\,\ell(z'_e).
 \tag{6}
$$
Here the $j$ tick coalesces the two systems, and the extra holding cost cancels the constant subtraction. This formula is also valid for a prescribed prefix action, such as taking no action. The difference of minima is bounded between the minimum and maximum of these differences.

Consequently below $N$ we have $0\le\ell(z)=O(\lambda^{N-n})$. Indeed iterate the preceding bounds as a controlled chain killed at the $j$ clock and stopped on hitting $N$. The remainder vanishes geometrically since killing has probability $b_j/\Theta$ per tick. To hit $N$ one needs at least $N-n$ arrivals before killing, with probability at most $(\lambda/(\lambda+b_j))^{N-n}$. The boundary payoffs tend to (5).

Fix now $S$ not containing $j$, and put
$$
 n_0=f+q+|S\cap\{1,\ldots,j-1\}|,\qquad L=N-n_0.
$$
Start at the tie state $z_S$. To reach $N$ at leading order there can be no completion in the prefix. On such paths, after the **first arrival** processor $a$ is busy or must be started. Thereafter all remaining prefix starts are forced by the strict clearing decisions: as the level increases by arrivals, use the successive idle processors whose queue cutoffs are reached. This gives a deterministic postassignment prefix at each level $n_0<h<N$, independent of departures below $j$, and independent of whether $a$ started at the initial level. More explicitly, the initially busy prefix processors stay busy, $a$ starts no later than the first arrival, and on each subsequent arrival the queue after existing commitments determines the next starts by the strict $Q_k$ rules for $k<j$. Idle ticks and completions of processors slower than $j$ do not change these prefix choices.

Let $M_h$ be the sum of busy prefix rates at these postassignment levels evaluated at $a=a_*$. Starting with $c_N=c_j$, set
$$
 c_h=\frac{c_{h+1}}{b_j+M_h}\qquad (n_0<h<N).
$$
Then the comparisons on these paths have $\ell=(c_h+o(1))\lambda^{N-h}$ at level $h$. To check this by backward induction, divide (6) by $\lambda^{N-h}$. Completions within the prefix give $O(\lambda)$ by the bound just proved. The arrival term contributes $c_{h+1}+o(1)$ before division by $\Theta$, and all remaining nonkilling terms preserve the level and the indicated prefix, though they may remove slower incumbents. The common constant solves this finite same-level system, and the row sums for continuation within the level are bounded strictly below one by killing. The statement applies equally to a pre-start state with the indicated strict optimal starts, since these starts are used on both sides.

Let $M$ be the busy prefix rate in $z_S$ before starting $a$. At $n_0$, if $a$ is started immediately, the same computation gives
$$
 P_{S+j}-P_S-1/b_j=(c_A+o(1))\lambda^L,\qquad
 c_A=\frac{c_{n_0+1}}{b_j+M+a_*}>0 .
 \tag{7}
$$
Here $S+j$ adjoins $j$. It remains to compare waiting. With $a$ idle, same-level ticks may lead to other tie states through loss of slower incumbents, so one must not assume identical decisions on the two sides. Nevertheless all these preassignment $\ell$'s divided by $\lambda^L$ have liminf at least $c_A$. To see this, minimize over the finitely many such same-level lower statuses (including $z_S$), and take a subsequential limiting minimum $u$. The action starting $a$ gives $c_A$; waiting gives at least
$$
 \frac{c_{n_0+1}+(\Theta_*-b_j-M)u}{\Theta_*},\qquad
 \Theta_*=R+a_*+\sum_k b_k,
$$
by (6). Thus $u$ is at least the minimum of this expression and $c_A$, impossible for $u<c_A$ by (7). For the prescribed first wait this proves
$$
 \liminf\frac{U(z_{S+j})-U(z_S)-1/b_j}{\lambda^L}
 \ \ge\ c_A\left(1+\frac{a_*}{\Theta_*}\right).
$$
The strict extra term comes from the clock at $a$ being idle on the wait branch. Both differences are $O(\lambda^L)$, hence
$$
 F_S-F_{S+j}=\Theta(\lambda^L)>0 .
 \tag{8}
$$
Only here and in (2), $\Theta(\cdot)$ denotes order of magnitude, not a clock rate.

The two-sided slope bounds of §4 translate (8) directly to the difference of roots. In a comparison of arbitrary subsets, flip the first differing bit $j$ first. Any subsequent change at a slower $k$ has strictly higher exponent since $Q_k>Q_j$ and the count of preceding busy bits has increased by at most $k-j$. This proves (2).

## 6. Common first-order shift and actual policy dependence

It suffices by (2) to prove (1) for $S$ empty, since all splitting exponents are at least two. At this root $a=a_*+O(\lambda)$. We have $g=\lambda/r+O(\lambda^2)$ from (3) at empty and clearing one arrival. Also
$$
 P_\varnothing-L_\varnothing=1/a+O(\lambda^2).
$$
Indeed apply the same killed comparison, now for processor $a$ itself starting with $q-1$ waiting and no lower processors busy, stopping when the fastest-pool count plus the queue reaches $f+q$. Before this level neither side needs any further slow start. At that level the difference after subtracting $1/a$ is zero at the base point by the clearing tie (if initially busy, completion before a predecessor only returns to the tie). Thus it is $O(\lambda)$ there by Lipschitz continuity, and the probability of reaching that level before the $a$ clock is $O(\lambda)$. The comparison works for signed boundary data by bounding absolute values.

Finally $P_\varnothing-V(z_\varnothing^+)=-1/a_*+O(\lambda)$: at the base point the extra arrival leads to starting $a$ and leaving $q$ waiting instead of $q-1$, with no further start needed at that queue, and the marginal clearing increment is the tied $1/a_*$. Hence (4) at the root becomes
$$
 0= R/a-(f+q)+\lambda(1/r-1/a_*)+O(\lambda^2).
$$
This gives (1).

These status distinctions can occur in ordinary operation, not just at arbitrarily imposed initial states. Starting from empty, take sufficiently many arrivals before departures so all processors must be busy. Then take only fastest completions until the queue clears, with immediate fastest replacement. Next let precisely $a$ and the unwanted slower incumbents finish, then take $q$ arrivals. Before the last arrival the waiting count is below $q$, so no new slow starts occur. Each such finite event pattern has positive probability. At parameters strictly between switches, the start-versus-wait choices at the resulting states are strict. In particular the OR test described in §1 is forced for stationary optimal event policies: on recurrent states such a policy with finite stationary mean must minimize (3). Indeed the nonnegative Bellman residual has stationary mean zero by telescoping, using bounded truncations of $V$ and dominated convergence since one-tick differences are $O(1+n)$ by the common tail formula. Recurrent states include arbitrarily large populations by arrival runs, hence the full busy states there by strict filling, and then the indicated states by the same draining and arrival patterns. $\square$

## Exact finite diagnostic

[check_light.py](check_light.py) uses rational arithmetic via SymPy to verify five four-processor instances, including the OR decision pattern. Run `python check_light.py` from this folder. It checks all feasible finite states and the full high-population tail in each instance; these checks illustrate the theorem and are not an asymptotic proof.
