# McKeown’s ergodic-arrival switch conjecture: tightness yes, finite mean no

McKeown, *Scheduling Algorithms for Input-Queued Cell Switches* (1995), [Chapter 4, printed pp.80–81](https://yuba.stanford.edu/~nickm/papers/nickMcKeown_thesis.pdf#page=90), conjectures stability of LQF and OCF for all ergodic admissible traffic, first for \(2\times2\) and then unrestricted. On [printed p.81, equation (8)](https://tiny-tera.stanford.edu/~nickm/papers/nickMcKeown_part4.pdf#page=29), he specifies finite limiting expected time-average queue occupancy as a possible definition (his Chapter 1 stability definition likewise refers to finite mean occupancy). On this interpretation the conjecture is **false**, for every policy, already \(2\times2\). On the stronger-than-rate-stability but weaker-than-finite-mean interpretation of *tight queue-state laws*, both original policies are **stable** for every jointly stationary ergodic bounded input with strict row and column slack, in any fixed switch dimension, and admit a stationary regime for fixed deterministic state-based tie-breaking. These two statements are compatible for the same arrival process.

Here LQF means a **maximum-weight matching** with queue lengths as weights, and OCF means a **maximum-weight matching** with ages of the head-of-line cells of the FIFO virtual-output queues as weights. Neither is the greedy/local matching with a similar name. Previous [McKeown–Mekkittikul–Anantharam–Walrand (1999)](https://web.stanford.edu/class/cs244/papers/mckeown02.pdf) gives finite-mean results under independent slot arrivals. [Dai–Prabhakar (2000), Definitions 2–3](https://people.orie.cornell.edu/jdai/publications/daiPrabhakar00.pdf#page=3) prove forward rate stability for the queue-length matching under a strong law, even including capacity-boundary rates; this means \(Q(t)/t\to0\), and is not the uniform tightness or stationary-regime claim here. [Altman–Liu–Righter (2000)](https://doi.org/10.1017/S0269964800143049) handle stationary ergodic traffic using a different preallocated scheduling scheme. Targeted exact-scope searches and both campaign repository indexes did not locate the all-ergodic pullback tightness theorem for the two original policies, or the exact finite-mean counterexample to (8). The obstruction to mean stability is the elementary residual-long-burst mechanism, not a new congestion phenomenon or a failure of throughput.

## 1. Refutation under the explicit finite-mean interpretation, even with independent ports

For each of the two input ports independently, take the stationary version of the following iid cycles. Draw a positive integer \(L\) with \(\Pr(L\ge l)\asymp l^{-\alpha}\), \(1<\alpha<3/2\), and all positive integers in its support. The cycle comprises \(L\) successive slots each sending one cell to output 1, then \(L\) successive slots each sending one cell to output 2, then \(4L+1\) slots with no arrivals. Each input process is stationary mixing: the countable phase chain of cycle length and progress is irreducible positive recurrent because the mean cycle length is finite, and aperiodic since the lengths \(6l+1\) have span one. The independent product is jointly stationary ergodic (indeed mixing). There is at most one arrival at each input in a slot. Every \(i,j\) rate is \(\mathbb EL/(6\mathbb EL+1)\), so each row and column rate is less than \(1/3\).

At an observation time let \(R_i\) be the number of immediately preceding consecutive slots that input \(i\) was sending to output 1. Stationary cycle occupation gives
\[
 \Pr(R_i\ge l)=\frac{\mathbb E[(L-l+1)_+]}{6\mathbb EL+1}
                \asymp l^{1-\alpha}\qquad(l\ge1).
\]
(The observation at the first slot of the output-2 stretch is included.) Hence \(Y=\min(R_1,R_2)\) has infinite mean by independence, since \(2(\alpha-1)<1\). In the last \(Y\) slots before any observation, two cells per slot arrived for output 1, but at most one could leave. From empty at time zero the combined queue for that output at time \(n\) is therefore at least \(\min(n,Y(n))\), for **any** scheduling rule. Its expectation diverges with \(n\), by stationarity of \(Y\) and monotone convergence, so the expected Cesàro mean in (8) is infinite in the limit. Its empirical mean also diverges almost surely: for each integer \(b\) use the stationary ergodic lower benchmark \(\min(b,Y(n))\) for all \(n\ge b\), then let \(b\uparrow\infty\). Any stationary regime has infinite mean queue length as well. The result uses neither unbounded arrivals within a slot nor correlation between ports.

## 2. Positive result: a deterministic backward barrier for LQF and OCF

For one two-sided realization \(A(t)\) of the vector of all arrivals in slot \(t\), assume bounded arrivals and the reverse one-sided law of large numbers
\[
 E(t)=\sum_{j=t}^{-1}(A(j)-\lambda)=o(|t|)\qquad(t\to-\infty).                 \tag{1}
\]
Here and below \(\lambda\) denotes the rate *vector*. The positive result will follow from (1), which holds almost surely by the ergodic theorem for the stationary input. Remove entries of zero mean, since they are absent on almost every stationary realization. A fixed finite slot operation is: begin with \(Q(t)\) at time \(t\), match and serve a cell from each selected nonempty queue, then add \(A(t)\). Thus \(Q(t+1)=Q(t)+A(t)-D(t)\) and each entry of \(D(t)\) is zero or one. We bound \(Q(0)\) simultaneously for all trajectories started empty at times \(-n,\ n\ge0\).

Use \(p_i=1\) for LQF and \(p_i=1/\lambda_i\) for OCF, and \(R(t)=(\sum_i p_i Q_i(t)^2)^{1/2}\); \(i\) now indexes active entries. Each \(\lambda_i<1\), so \(p_i\ge1\) and \(\sum_i p_i Q_i\ge R\). There is a deterministic bound \(D_0\ge1\) on the norm of each increment of \(Q\) in this weighted Euclidean norm. Fix \(\epsilon>0\) so that \(\lambda+\epsilon\mathbf1\), supported on active entries, is substochastic on rows and columns. The bipartite matching polytope expresses this vector as a convex combination of matching service vectors.

For LQF the decision maximizes the objective with weights \(p_iQ_i(t)\). For OCF, if the head of queue \(i\) arrived in slot \(b_i<t<0\), its age is \(w_i=t-b_i\), and
\[
 Q_i(t)=\sum_{j=b_i}^{t-1} A_i(j).
\]
All later arrivals to that queue are still waiting by FIFO; with at most one arrival per active queue per slot there is no endpoint correction (a bounded batch would give only a bounded correction). For an empty queue \(w_i=Q_i=0\). For any \(\eta>0\), (1) gives \(|E(t)|\le\eta |t|\) at all sufficiently negative \(t\), where \(|\cdot|\) is the ordinary Euclidean norm. Since \(b_i\le t\), this gives
\[
 |Q_i(t)-\lambda_i w_i|\le\eta(2|t|+w_i).
\]
Consequently if \(R(t)\le\gamma |t|\), with any \(0<\gamma\le1\) and \(\eta<\min_i\lambda_i/2\), then \(w_i\le C|t|\) and
\[
 \max_i|w_i-p_iQ_i(t)|\le C\eta |t|.                                        \tag{2}
\]
The constant is independent of \(\gamma,\eta\) in these ranges. Thus in either policy the actual service (the matched vector with empty services removed) satisfies
\[
 (pQ(t))\cdot (\lambda-D(t))\le-\epsilon R(t)+C\eta|t|
\]
at such times. This follows from comparing its weight to the available fractional vector \(\lambda+\epsilon\mathbf1\); (2) changes each comparison by at most a fixed multiple of \(\eta|t|\), and empty queues have zero weight. Expanding the squared norm yields
\[
 R(t+1)^2-R(t)^2\le D_0^2-2\epsilon R(t)+C\eta |t|
                      +2(pQ(t))\cdot(A(t)-\lambda).                        \tag{3}
\]

Choose \(0<\gamma<\min(1,\epsilon/8)\) and set \(d=\gamma/(4D_0)\). We claim that no empty-start trajectory can first cross the barrier \(\gamma |t|\) at a sufficiently negative integer \(t\). If it did, put \(u=|t|\), \(l=\lfloor du\rfloor\). The trajectory must have started by \(t-l\), since its norm can increase by at most \(D_0\) each slot. Throughout \([t-l,t)\) the norm is at least \(3\gamma u/4\) by this same increment bound and at most \(\gamma |s|\) by the first crossing, so (3) applies. The arrival noise sums to \(O(\eta u^2)\) over this block: partial sums of \(A(s)-\lambda=E(s)-E(s+1)\) have norm at most \(2\eta(u+l)\), and discrete summation by parts costs at most a constant times \(R(t-1)+D_0 l=O(u)\), using the weighted norm and a fixed conversion for \(pQ\). Choose \(\eta>0\) sufficiently small depending on the fixed \(\gamma,d,\epsilon\), and then \(u\) large. Summing (3), the bounded per-slot error \(D_0^2l\), accumulated \(C\eta (u+l)l\), and that noise can together be made at most \((\epsilon\gamma/2)ul\), since \(l\ge du/2\). Hence
\[
 R(t)^2-R(t-l)^2\le -\epsilon\gamma u l.
\]
But the previous below-barrier bound and the crossing give
\(R(t)^2-R(t-l)^2\ge-\gamma^2(2u+l)l\), a contradiction since
\(\gamma(2+d)<\epsilon\). The time threshold depends on the arrival path only through its reverse law (1), and is independent of the empty-start time and the choices of ties.

It follows that there is a path-dependent finite \(T\) such that every empty-start trajectory that starts before \(-T\) has \(R(-T)\le\gamma T\); the last \(T\) slots add at most \(D_0T\). Those starting between \(-T\) and zero satisfy the same bound. This proves the promised **almost sure simultaneous pullback bound**
\[
               \sup_{n\ge0} R^{(-n)}(0)<\infty .                            \tag{4}
\]
No independence between current backlog and future arrivals, no mixing rates, and no monotone queue coupling are required.

## 3. Tightness and stationary regimes

For stationary input, the state at time \(n\) from empty at time zero has the same law as at time zero from empty at \(-n\). Thus (4) gives tightness of all these state laws. If the state also records ages, (1) and FIFO imply for any nonempty queue at zero that \(Q_i(0)\ge(\lambda_i/2) w_i(0)\) once its age exceeds a path-dependent finite threshold; for smaller ages there is already a bound. All waiting cells have age at most the head-of-line age. Hence the full finite FIFO age-list state is tight as well, simultaneously over the starting times.

For deterministic state-based tie-breaking, use the compact two-sided arrival environment (bounded slots take values in a finite alphabet) with its stationary law and the countable discrete space of FIFO age lists. The skew-product transition shifts the environment and applies one slot of the policy, which is continuous since it uses the current discrete state and one arrival coordinate. The successive joint laws from empty are tight as just proved. Their Cesàro averages have a weak subsequential limit with the same environment marginal, invariant under this transition by continuity and telescoping. This constructs a stationary regime, not a uniqueness or convergence theorem. Its first moment need not exist, as §1 shows even for independent arrival processes at the two input ports (not independent in time).
