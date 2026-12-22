# Sharp rare-batch optimum and exact CLEAR loss in Aldous's bacon-and-eggs model

Research draft, 18 December 2026. [Aldous's March 2009 *Bacon and eggs* problem](https://www.stat.berkeley.edu/~aldous/Research/OP/bacon.html) asks whether some explicit policy approximates optimal long-run waiting cost by a universal factor for monotone subadditive batch times. Its arriving tasks are rate-one Poisson with independent uniform types, and are charged through batch completion. The problem was already posed in [Aldous–Miyazawa–Rolski (2001), §5, (5.1), p. 632](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/12F1B55C700A701D45D1D890EDA69E22/S0021900200018799a.pdf/on_the_stability_of_a_batch_clearing_system_with_poisson_arrivals_and_subadditive_service_times.pdf#page=12), which explicitly says that the all-inbox policy CLEAR can have an unbounded ratio even with two types and unit cost. The new conclusions here are the exact leading costs of the optimum and CLEAR, and a work-conserving threshold attaining the former in an explicit family with strictly increasing, strictly subadditive times. The old qualitative unbounded ratio is not claimed as new, and the existence of some universal constant-factor strategy is not decided.

The 2001 article's Corollary 4.2 also gives the standard stationary CLEAR cost identity used below. [Chen–Wang (2022)](https://doi.org/10.1016/j.orl.2022.04.004) study a batch server that serves one class at a time with a common fixed duration and give a fluid-motivated priority rule; that model has neither mixed batches nor the class-dependent service durations below.

## 1. Model and result

Take a large \(L\), put \(s=10\log L<L\), and let a type be slow if it lies in a fixed interval of length \(p=p_L\) in the uniform type space. Write \(\lambda_f=1-p\) for the fast arrival rate. The independent marked Poisson substreams have rates \(p,\lambda_f\). Set all costs equal to 1. A nonempty batch \(B\) has duration
\[
 S(B)=\max_{j\in B}d_j+1-2^{-|B|},\qquad
 d_j=\begin{cases}L&\text{slow},\\s&\text{fast}.\end{cases}
\]
The size term is strictly increasing, and \(g(a+b)\le g(a)+g(b)\) for \(g(a)=1-2^{-a}\); the maximum term is strictly subadditive for disjoint nonempty batches because the two maxima are positive. Thus the literal inequalities in Aldous's model hold. For future reference write \(D=L+1\) and \(S=s+1\); slow-batch durations lie in \([L,D]\), and fast-only durations in \([s,S]\).

An online policy starts single nonpreemptive batches using only arrived information; jobs cannot be inserted into a batch already in service. Holding cost is the number of all uncompleted jobs, including those in service. Write \(W_*\) for the infimum of the long-run expected average holding costs starting empty, and \(W_{\mathrm{all}}\) for the cost of the all-inbox rule. Both the greedy and the explicit comparison policy here start a nonempty batch immediately at completion if any tasks are waiting; if none, they start at the next arrival. The lower bound even allows voluntary idling. Thus either convention about voluntary idling is covered.

If
\[
   pL\longrightarrow0,\qquad q:=L\sqrt p,\qquad q/\log L\longrightarrow\infty,
   \tag{1}
\]
then
\[
   W_*\sim q,\qquad W_{\mathrm{all}}\sim \frac{pL^2}{2},
   \qquad W_{\mathrm{all}}/W_*\sim q/2.
   \tag{2}
\]
For instance \(p=L^{-3/2}\) works. The scarce-slow work \(pL\) tends to zero, and the congestion batch parameter of Aldous–Miyazawa–Rolski is exactly zero since all \(S(B)\le D\) for each fixed model. We do not assume ordinary individual-service light traffic for fast tasks.

## 2. A universal lower bound by charging the batch jump

Let \(N(t)\) be the number of slow jobs not yet put into service, and let \(b_j\ge1\) be the slow size of the batch starting at slow-capable start time \(t_j\). Start empty and fix a horizon \(T\). The process \(N\) has Poisson up-jumps of rate \(p\), and these downward batch jumps. Apply compensation to the increasing convex function
\[
 \varphi_R(x)=\int_0^x 2\min(v,R)\,dv .
\]
Its increase at a unit arrival is at most \(2N(t-)+1\), and at a simultaneous online start the arrival can be accounted for first. The terminal \(\varphi_R(N(T))\) is nonnegative. Letting \(R\uparrow\infty\) gives
\[
 \mathbb E\sum_{t_j\le T}b_j^2
 \ \le\ pT+2p\int_0^T\mathbb E N(t)\,dt,
 \tag{3}
\]
since the actual quadratic drop \(2N(t_j-)\,b_j-b_j^2\), with the preselection count including any triggering arrival, is at least \(b_j^2\). This argument does not assume a finite stationary second moment, or stationarity at all.

At every slow-capable start \(t_j\le T-L\), fast arrivals in its first \(L\) time units necessarily wait through the remaining part of those \(L\) units. The expected conditional area is \(\lambda_f L^2/2\), by strong Markov for Poisson arrivals at the start. These intervals are disjoint, and their charges are for fast jobs, whereas (3) counts waiting slow jobs. There are at most two slow-capable starts in the terminal interval of length \(L\). Combining the two charges, the expected average of total holding cost is at least
\[
 \frac1{2pT}\mathbb E\sum_{t_j\le T}
       \big(b_j^2+\lambda_f pL^2\big)
      -\frac12-O(L^2/T).
 \tag{4}
\]
Put \(d=\inf_{m\in\mathbb N}(m+\lambda_f pL^2/m)\). The sum in (4) is at least \(d\,\mathbb E\sum b_j=d(pT-\mathbb E N(T))\). If the expected average cost is bounded along horizons tending to infinity, then \(\mathbb E N(T)=o(T)\) along those horizons: for \(u\le T\), \(\mathbb E N(u)\ge \mathbb E N(T)-p(T-u)\), and \(\mathbb E N(T)\le pT\); integration gives \(\int_0^T\mathbb E N(u)\,du\ge (\mathbb E N(T))^2/(2p)\). Hence every finite-cost policy has long-run lower bound
\[
 W\ge\tfrac12\left[\min_{m\ge1}(m+\lambda_f pL^2/m)-1\right]
     \ge L\sqrt{\lambda_f p}-\tfrac12.
 \tag{5}
\]

## 3. Matching upper bound without voluntary idling

Set \(m\) to a nearest positive integer to \(q\). At a free epoch, take all waiting jobs in a slow batch if at least \(m\) slow jobs are waiting, or if there are some slow jobs but no fast jobs. Otherwise take all waiting fast jobs in a fast-only batch. Wait only when there are no jobs. A cycle is the period between successive slow batch starts. Let \((F_0,B_0)\) be the initial fast and slow batch counts, let \(l\in[L,D]\) be its duration, and denote by \(\sigma\) the time until the \(m\)-th fresh slow arrival after this start. Given the past at the start, the two fresh streams are independent Poisson, \(\sigma\) is gamma with mean \(m/p\), and \(l\) is predetermined. Write \(\mathcal T\) for the cycle length. Pathwise \(\mathcal T\le\sigma+D+S\): an early forced slow start can only shorten the cycle, and otherwise crossing the threshold waits at most the residual of the service then in progress.

Before time \(\sigma\), a premature next slow start must be preceded by an interval of service with no fresh fast arrivals: either the initial slow service or a fast-only service starting before \(\sigma\). At any such fast start the event of starting before \(\sigma\) and the duration are already known, and the conditional probability of no new fast arrival during that service is at most \(e^{-\lambda_f s}\). Pathwise there are at most \(1+\sigma/s\) fast-only starts before \(\sigma\), since their durations are at least \(s\). The initial slow service has probability at most \(e^{-\lambda_f L}\) of no fresh fast arrival. Therefore, uniformly over the initial batch,
\[
 \Pr\{\mathcal T<\sigma\mid\text{initial history}\}
    \ \le\ e^{-\lambda_f L}+(1+m/(ps))e^{-\lambda_f s}=o(1).
 \tag{6}
\]
For the last equality use \(\lambda_f\ge1/2\) eventually, \(s=10\log L\), and \(m/p=O(L^2)\) under (1). This conditioning is at the **start** of the preceding service, never on a future empty event.

At the next slow start all fresh slow jobs are taken. Write their count as \(B_1\) and the next fast count as \(F_1\). The stopped Poisson identity gives \(\mathbb E B_1=p\mathbb E\mathcal T\); (6) yields
\[
   \frac{m}{p}(1-o(1))\le\mathbb E\mathcal T\le m/p+D+S .
   \tag{7}
\]
For \(F_1\), an early forced start has \(F_1=0\). When \(\sigma\le l\), it is bounded by the fresh fast count up to \(D\) on \(\{\sigma\le D\}\). When \(\sigma>l\) and there was no premature start, the start is either directly from idle with no fast pending, or follows the fast-only service straddling \(\sigma\). That service cleared its entire fast backlog at its start, and all newly pending fast jobs are among the arrivals in \(((\sigma-S)_+,\sigma+S]\). Conditional on initial history, the fresh fast process is independent of \(\sigma\). In particular
\[
 \mathbb E F_1\le \lambda_f D\Pr(\sigma\le D)+2\lambda_f S
          \le O(L\sqrt p+S),
 \tag{8}
\]
with \(\Pr(\sigma\le D)\le pD/m\) by the first-moment Poisson bound.

For clarity, the cycle and batch stationary calculations below are justified by genuine regeneration. At any slow start, the event that exactly one arriving job by time \(L\) is slow and there are no other arrivals through \(D\) has probability \(pL e^{-D}>0\), uniformly in current counts. It makes the next slow-start state \((F_1,B_1)=(0,1)\) by the forced work-conserving rule. The count state at slow starts is Markov, by the independent future Poisson streams and the fact that batch times and controls depend only on these counts. At returns to \((0,1)\) the future cost process regenerates. For each fixed \(L,p\) the number of cycles to such a return has a geometric tail. Uniform conditional bounds on all moments of the cycle length and the **next** initial counts follow from \(\mathcal T\le\sigma+D+S\) (the fresh slow count at the latter bound has the law of \(m\) plus fresh Poisson increments; the fast count is Poisson at an independent gamma plus a constant). Current-cycle area is bounded by duration times the sum of initial and new job counts. Thus cycle areas have bounded second moments after the first cycle, for each fixed model; Cauchy–Schwarz with the geometric return tail supplies integrable regenerative rewards and lengths. The first slow start from empty is no later than the first \(m\)-th slow arrival plus \(S\), and has finite preparation cost. Renewal reward gives the stationary cycle ratio for the long-run expected average from empty. In the stationary slow-start law, \((F_0,B_0)\) and \((F_1,B_1)\) have the same distribution.

Bound the expected rewards in that cycle law:
* Initial jobs pay at most \(D(F_0+B_0)\), with expectation \(o(L^2)\) by (7)–(8), since \(p\mathbb E\mathcal T=O(m+pL)\) and \(m=O(L\sqrt p)\).
* Fresh fast jobs during the initial slow service have expected residual area \(\lambda_f\mathbb E l^2/2\). Those still in the cycle after that service are completed within the first ensuing fast-only service of length at most \(S\), or the cycle has already ended. This adds at most \(\lambda_f DS\). Every later fast arrival pays at most \(2S\) *within the current cycle*, being cleared by at most the next fast batch, unless the next slow start ends the cycle first. These later arrivals add at most \(2S\lambda_f\mathbb E\mathcal T\) by stopping the fresh fast Poisson count. Both extra terms are \(o(L^2)\), the latter using \(S/m\to0\). Any fast jobs carried over the next slow start are counted as initial jobs in the next cycle, not lost from the accounting.
* Fresh slow jobs pay as pending jobs until the next slow start. Up to \(\min(\mathcal T,\sigma)\) their area is bounded by that up to \(\sigma\), with mean \(m(m-1)/(2p)\) by the \(m\) exponential spacings. If \(\mathcal T\ge \sigma\), the remaining interval has length at most \(D+S\); its area is at most that length times \(m\) plus the fresh slow count over a further \(D+S\) interval, multiplied by \(D+S\). Its expectation, \(O((D+S)(m+p(D+S)))\), is \(o(L^2)\). This uses fresh Poisson increments after the threshold time, with no conditioning on whether the next start was premature.

The expected cycle area is therefore at most \(L^2/2+m(m-1)/(2p)+o(L^2)\). Divide by (7), use \(m\sim q\), and combine with (5) to obtain \(W_*\sim q\). In particular, the premature-start estimate was used only to lower-bound the cycle length; no expectation was estimated merely by multiplying a rare probability by an unbounded reward.

## 4. Exact leading cost of the all-inbox rule

At any batch start this rule takes every pending job. Its batch-start count state regenerates with uniformly positive probability in the fixed state \((1,0)\): no arrivals during the current service, then a first fast arrival. All durations are bounded by \(D\), followed if necessary by an independent rate-one empty wait; fresh counts have uniform moments. Finite moment regeneration and compensation give a stationary batch-start law, with total start rate \(\beta_{\rm all}\le1/s\) and slow-start rate \(\beta_g\). In the batch-start law the rate of jobs taken is 1, and the rate of slow jobs taken is \(p\) (equivalently apply Poisson stopping and count conservation on regenerative intervals).

Conditional on the preceding start's state and on the next batch being slow, the next slow count is a mixture of one (if the next batch is triggered after an empty wait) and a Poisson\((p\,l_{\rm prev})\) count conditioned positive. Its conditional mean is between 1 and \(1+pD\), using \(x/(1-e^{-x})\le1+x\). Thus \(p/(1+pD)\le\beta_g\le p\), so \(\beta_g\sim p\). The current fast count conditional on the preceding state and on the next being slow is at most \(\lambda_f l_{\rm prev}\) in expectation, by independence of fast and slow counts during the previous service, and zero fast jobs in the empty-wait slow-trigger case. Conditional on the next being slow, the chance that the previous was slow is at most \(p(D+1)\): given a previous slow start, the next is slow only if there is a fresh slow arrival during its service or if an empty-wait arrival is slow, probability at most \(p(D+1)\). Divide the joint probability by the common stationary slow-batch probability at the two consecutive starts. Consequently the mean initial fast count per slow batch is at most \(S+p(D+1)D=o(L)\).

During any service of length \(l\) the expected fresh-arrival residual area is \(l^2/2\), by rate-one Poisson sampling at its start. Its contribution per unit time is \((1+o(1))\beta_g L^2/2+O(\beta_{\rm all}S^2)=(1+o(1))pL^2/2+O(s)\). Initial jobs in fast-only service charge at most \(S\) per taken job, for total rate cost \(O(s)\). Initial slow jobs charge at most \(pD\). Initial fast jobs in slow service charge at most \(D\beta_g\,o(L)=o(pL^2)\) by the previous paragraph. Idle time has no jobs. Since \(s=o(pL^2)\) under (1), these estimates prove the second equivalent in (2).