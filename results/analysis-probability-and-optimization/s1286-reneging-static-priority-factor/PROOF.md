# A sharp static-priority factor for Ward’s reneging queue

Research draft, 18 December 2026; independently checked within the project, not externally refereed. [Ward (2019), printed pp. 313–314](https://pubsonline.informs.org/doi/pdf/10.1287/stsy.2019.0048#page=2) asks, among other things, for a bound on its proposed state-independent static priority relative to optimum. For the two-class exponential model with equal service rates, there is a sharp factor, valid at **each fixed number of servers**, and an exact-optimality regime. The threshold-policy and general-distribution questions are not asserted here.

## 1. Statement

There are \(n\ge1\) identical servers, two independent Poisson arrival streams with rates \(\lambda_i>0\), independent exponential services of a common rate \(\mu>0\), and independent exponential patience clocks of rates \(\theta_i>0\). Patience ends when service starts. Policies are nonanticipating, nonpreemptive and work-conserving, and select head-of-line jobs within a class, as in Ward's model. In particular, unrevealed patience and service clock values cannot be used for scheduling. A class \(i\) abandonment costs \(p_i>0\). For comparison start from the same initially empty system, or the same finite admissible state with standard remaining clocks, and write \(R_i^\pi(t)\) for cumulative abandonment under policy \(\pi\).

Label the classes so that \(c_1=p_1\theta_1\ge c_2=p_2\theta_2\), and use class 1 first in a tie. Write \(g\) for giving class 1 strict waiting priority. For every policy \(\pi\) and every \(t\),
\[
 \mathbb E\sum_i p_iR_i^g(t)
 \ \le\ \max(1,p_2/p_1)\,\mathbb E\sum_i p_iR_i^\pi(t).
 \tag{1}
\]
In particular, \(g\) is exactly optimal for Ward's long-run expected average cost when \(p_1\ge p_2\). When \(p_1<p_2\), \(p_2/p_1\) is the best uniform factor, even for any fixed \(n\) and fixed \(\mu\) and fixed penalty pair. Thus there is no parameter-free constant-factor bound for the stated rule. This is a bound on the indicated rule, not a characterization of the best dynamic or threshold policy outside the optimality regime.

## 2. Two pathwise count comparisons

Let \(L\) be the total number present, \(B=\min(L,n)\) the number in service, and \(Q_i\) the waiting counts, so \(Q_1+Q_2=(L-n)_+\). The in-service classes need not agree across systems. Conditional on the full revealed history, the total completion intensity is \(\mu B\), independently of those classes; each busy server has the same completion hazard. Use common class arrivals and a common potential-completion clock of rate \(n\mu\), with a fresh uniform mark on \([0,n]\) accepted in a system if at most \(B\). Conditional on acceptance, select a uniform busy server (and implement that system's policy); this has the correct individual intensities. A completion lowers \(L\) by one whether or not a waiting job immediately enters service. A class \(i\) abandonment lowers \(L,Q_i\) by one and has intensity \(\theta_i Q_i\). All count couplings below may be realized by splitting predictable transition intensities into simultaneous and separate jumps. Within a class, an abandonment selects a uniform waiting member in each marginal, and service uses its own head of line. Thus the construction also accommodates policies using additional past history. There is no explosion since each system has at most its initial number plus its arrivals in departures on bounded intervals.

**Case A: \(\theta_1\le\theta_2\).** Maintain
\[
 L^g\le L^\pi,\qquad Q_1^g\le Q_1^\pi .
 \tag{2}
\]
Arrivals preserve the total order; if a new class 1 job joins the waiting line in \(g\), the other system is also full. Completions are synchronized at equal totals. At equal positive \(Q_1\) both systems are full, and \(g\) removes one from that queue at a common completion, so its queue remains no larger. An inequality with positive integer slack cannot be reversed by jumps of size at most one in the same direction.

For abandonments match same-class rates as far as possible. Away from total equality this suffices; at equality of the first queues their class 1 abandonment clocks are identical. At equal totals, the total waiting counts coincide. If \(d=Q_1^\pi-Q_1^g\ge0\), the excess class 1 abandonment intensity of \(\pi\) is \(\theta_1 d\), and the excess class 2 intensity of \(g\) is \(\theta_2 d\). Pair the entire former with the latter, leaving only possible extra \(g\) jumps. Thus every \(\pi\) abandonment at a total tie is also a \(g\) abandonment. If \(d=0\) everything is matched by class; if \(d>0\) the paired jump only reduces the first-queue slack by one. This establishes (2). Since \(c_1Q_1+c_2Q_2=(c_1-c_2)Q_1+c_2(L-n)_+\), the \(g\) abandonment-cost intensity is pathwise no larger. Integration proves (1) with factor one (in this case \(p_1\ge p_2\) follows from the assumed cost-rate order).

**Case B: \(\theta_1\ge\theta_2\).** Maintain instead
\[
 L^g\ge L^\pi,\qquad Q_2^g\ge Q_2^\pi.
 \tag{3}
\]
If a new class 2 job joins the waiting line in \(\pi\), it does so in \(g\). Every \(\pi\) completion is also a \(g\) completion. At equality of the positive class 2 queues, if \(g\) dispatches class 2, it must have no class 1 waiter, so \(L^g=n+Q_2^g\). By the total order and the identical positive class 2 count, \(\pi\) then also has \(L^\pi=n+Q_2^\pi\) and no class 1 waiter. Both systems dispatch class 2. Thus all arrival and service transitions preserve (3).

Match same-class abandonment rates as far as possible. Every class 2 abandonment in \(\pi\) is matched by one in \(g\), at all states. At equal totals, write \(d=Q_2^g-Q_2^\pi\ge0\). The excess class 2 abandonment intensity of \(g\) is \(\theta_2d\), at most the excess class 1 intensity \(\theta_1d\) of \(\pi\). Pair the entire former with the latter, leaving only possible extra \(\pi\) jumps. Then at a total tie every \(g\) abandonment is also a \(\pi\) abandonment; queue equality and positive slack are preserved as before. Away from a total tie, same-class matching suffices. It follows that \(R_2^g(t)\ge R_2^\pi(t)\) pathwise. Writing \(J^\pi(t)\) for completed services, we also have \(J^g(t)\ge J^\pi(t)\) and, by conservation under the common arrivals and initial state,
\[
 R_{\mathrm{tot}}^\pi(t)-R_{\mathrm{tot}}^g(t)
 =L^g(t)-L^\pi(t)+J^g(t)-J^\pi(t)\ge0.
 \tag{4}
\]
If \(p_1\ge p_2\), write cost as \(p_1R_{\mathrm{tot}}-(p_1-p_2)R_2\); both terms favor \(g\). If \(p_1<p_2\), use
\[
 \sum_i p_iR_i^g\le p_2 R_{\mathrm{tot}}^g
 \le p_2 R_{\mathrm{tot}}^\pi
 \le(p_2/p_1)\sum_i p_iR_i^\pi .
\]
These are pathwise inequalities for the coupling in Case B. This completes (1), without requiring stationarity of the competing policies.

## 3. Sharpness at a fixed server count

Fix \(n,\mu\) and \(p_1<p_2\). Choose \(0<\lambda_i<n\mu\) with \(\lambda=\lambda_1+\lambda_2>n\mu\). For \(\epsilon\downarrow0\), take \(\theta_2=\epsilon,\ \theta_1=K\epsilon\) for a fixed \(K>p_2/p_1\), so the specified index strictly favors class 1.

Here are the steady-state facts used for either priority order. Regardless of the waiting class mix, the total departure intensity lies between \(\mu\min(L,n)+\theta_{\min}(L-n)_+\) and its counterpart with \(\theta_{\max}\). Coupling downward jumps at equal levels compares \(L\) above with the single-abandonment-rate birth-death count using \(\theta_{\min}\), and below with the one using \(\theta_{\max}\). For each positive \(\epsilon\) the upper chain has all stationary moments finite (its death rates eventually grow linearly); starting empty it is dominated by its stationary copy. Under either fixed priority the waiting counts and total form a countable-state Markov chain, and the negative drift of \(L\) off a finite set gives positive recurrence on the empty state's communicating class. All finite states can reach empty with positive probability by withholding arrivals and letting current jobs depart. Therefore the stationary laws give the long-run expected cost from empty: continuous-time convergence on this class and domination by the upper chain give convergence of expected queue costs and hence their time averages. Abandonment-cost rates are exactly their queue intensities in expectation.

The priority class \(h\) has \(Q_h\) dominated by the birth-death queue with birth \(\lambda_h\) and death \(n\mu\) whenever positive. Couple class \(h\) arrivals to every comparison birth and the common potential service clock to its deaths. When \(Q_h>0\) all servers are busy, and every such completion removes one high-priority waiter; abandonments only decrease it further. Thus its stationary abandonment rate is at most \(\theta_h\lambda_h/(n\mu-\lambda_h)=O(\epsilon)\).

For the lower total-count comparison, the birth-death chain with rate \(K\epsilon\) has unnormalized stationary weights
\[
 w_0=1,\qquad
 w_k=\prod_{j=1}^k\frac{\lambda}{\mu\min(j,n)+K\epsilon(j-n)_+}.
\]
As \(\epsilon\downarrow0\) the normalizer diverges by taking successively larger fixed partial sums, since the limiting tail weights grow geometrically with ratio \(\lambda/(n\mu)>1\). The numerator for the event \(L<n\) is bounded independently of \(\epsilon\). Consequently both priority queues have \(\mathbb E B\to n\). By stationary conservation the total abandonment rate is \(\lambda-\mu\mathbb EB\to\lambda-n\mu>0\). Combined with the vanishing high-priority abandonment, this gives limiting costs \(p_2(\lambda-n\mu)\) for \(g\) and \(p_1(\lambda-n\mu)\) for the reverse priority. Inequality (1) lower-bounds the optimum by \(p_1/p_2\) times \(g\)'s cost; reverse priority upper-bounds the optimum. Their matching limits show that \(g\)'s ratio tends to \(p_2/p_1\). The strict-index instance uses finite positive arrival, patience and service parameters for each \(\epsilon>0\).

## 4. Prior and scope

[Atar–Giat–Shimkin (2010)](https://doi.org/10.1287/opre.1100.0826) and [Puha–Ward (2019), §§6–7](https://www.csusm.edu/profiles/users/apuha/pwtutorial.pdf#page=17) analyze fluid-scaled abandonment and priority, not the above uniform finite-server cost comparison. [Kim–Randhawa–Ward (2018)](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=2722085) study dynamic scheduling via a many-server diffusion control problem. [Sarhangian–Balcioğlu (2013), §3](https://doi.org/10.1017/S0269964813000065) analyze waiting times under a specified nonpreemptive static priority in the identical-rate multiclass setting; that does not compare with every adaptive policy. The [related Northwestern thesis, §2.2 and Theorem 2.6](https://arch.library.northwestern.edu/downloads/dn39x167h?locale=en#page=62) allows preemption, abandonment while in service, and finite class capacities, a different decision model. Here no scaling in the number of servers is needed, and the sharpness family varies patience at a fixed server count. We address only Ward's stated static-order comparison in the common exponential service-rate case.
