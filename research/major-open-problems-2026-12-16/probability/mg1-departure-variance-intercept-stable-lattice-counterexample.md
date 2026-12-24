# The \(M/G/1\) departure-variance intercept: stable yes, overloaded no in general

**The exact 2015 target.** [Hautphenne–Kerner–Nazarathy–Taylor, EJOR 242 (2015), pp.461–463, Conjecture 1 and Proposition 6](https://people.smp.uq.edu.au/YoniNazarathy/pub/queueVarOutputIntercepts_v18_submission1.pdf#page=8) conjecture, away from critical load and with a finite third service moment and finite initial queue variance, that \(v(t)=\operatorname{Var}D(0,t]\) has a linear asymptote \(v t+b+o(1)\). The proposed slopes are the arrival rate below capacity and the service renewal variance rate above capacity. Here we prove the finite intercept on the **stable** side for FCFS, with an arbitrary independent finite-second-moment initial state as specified below, and disprove the **overloaded** assertion even with deterministic service and an empty initial queue. This is not the separate 1975 Daley characterization of *exactly* Poisson variance for all \(t\), nor a statement about the critically loaded case or about all nonlattice overloaded services.

The 2015 paper computes the stationary stable intercept *conditional on its existence*. An [earlier Nazarathy–Kerner attempt (2009)](https://people.smp.uq.edu.au/YoniNazarathy/pub/0660.pdf) explicitly warns of a major flaw; its busy-cycle reward intercept was not valid for the within-cycle departure counting process. [Whitt–You (2018)](https://www.columbia.edu/~ww2040/Dep_stsy_2018.pdf) discuss the 2015 intercept and concentrate on a different heavy-traffic problem. Targeted searches for a later proof of the 2015 existence assumption or the exact overloaded counterexample did not locate it. The argument below works directly with departure counts at the stated real observation time.

## 1. Stable system: statement and coupling and count estimates

Let \(\lambda>0\) be the arrival rate, \(m_j=\mathbb EB^j\), \(0<\rho=\lambda m_1<1\), and \(m_3<\infty\). Service requirements can be nonnegative. If zero service creates simultaneous departures, order them in FCFS order and count all of them; the state at each time is taken after all due instantaneous departures. Interchange of the order between a positive-time arrival and an older service completion has probability zero. Write \(Q_t\) for count in the system. At time zero allow a list of \(Q_{\rm in}\) customers of total residual workload \(W_{\rm in}\), independent of the future marked Poisson input, with
\[
                   \mathbb E Q_{\rm in}^2+\mathbb E W_{\rm in}^2<\infty.    \tag{1}
\]
In particular this holds for any independent initial count of finite variance with i.i.d. fresh initial service requirements. The origin is taken after any immediately forced zero-work departures; \(D(0,t]\) excludes those at the origin. Let \(Q_\pi,W_\pi\) denote the stationary count and workload, and \(w=\mathbb EW_\pi=\lambda m_2/[2(1-\rho)]\). We prove
\[
\boxed{\displaystyle
 v(t)=\lambda t+b+o(1),\qquad
 b=\operatorname{Var}Q_{\rm in}+\operatorname{Var}Q_\pi
    -2\lambda\left(w+m_1+\frac{\lambda(2m_1w+m_2)}{2(1-\rho)}\right).}         \tag{2}
\]
We prove FCFS directly. With i.i.d. fresh initial services, the count process has the same law for any work-conserving nonpreemptive discipline that can draw i.i.d. service requirements when service starts (rather than inspecting waiting service marks). We do not extend the explicit arbitrary-residual initial-state scope to policies which reorder already known heterogeneous initial requirements.

We use three elementary bounds. First, if \(N_B(u)\) is the ordinary renewal count of successive i.i.d. service durations, then
\[
                    \mathbb E(2+N_B(u))^p\le C_p(1+u)^p                   \tag{3}
\]
for fixed \(p\ge1\), even if some durations are zero. Indeed \(\Pr(N_B(u)\ge n)\le e^{a u}(\mathbb E e^{-aB})^n\) for \(a>0\), and the geometric base is less than one; summing beyond a constant times \(1+u\) proves (3). A count of departures of customers with fresh marks in an interval of length \(u\) is stochastically bounded by one first departure plus \(N_B(u)\) (unused idle time can only reduce it). This applies after an arbitrary initial residual if only later fresh customers are being counted: expose the first such departure in the interval, then unused service marks are fresh. One may expose service marks in the order service begins, or only as needed in the completion-time recursion. Future marks after the first completion are independent before they are read. For zero-duration ties use the first departure in FCFS order; the fresh renewal count includes possible zero increments at its left endpoint.

Second, the time \(T_x\) to clear a total initial workload \(x\), with the same ordinary future input, satisfies
\[
         \mathbb E T_x=\frac{x}{1-\rho},\qquad
         \mathbb E T_x^2\le C(x+x^2).                                     \tag{4}
\]
The workload is independent of how the initial work is split. Regarding it as one deterministic initial service, its time is \(x\) plus the sum of a Poisson\((\lambda x)\) number of independent generic busy periods, by the usual service-offspring decomposition (each later service of length \(B\) contributes Poisson\((\lambda B)\) new jobs). The subcritical recursion gives finite first and second busy-period moments \(m_1/(1-\rho)\) and \(m_2/(1-\rho)^3\), proving (4). These equations can equally be applied to finite-depth service trees and passed by monotone convergence, so moment finiteness is not assumed in solving them.

Third, couple an empty queue, the given initial queue, and an independent stationary initial queue using the same future arrivals and service sizes by customer. Both other queues contain at least as many customers as the empty-start queue, since adding an initial prefix can only delay the original customers' departures. Any two queues coalesce when the larger initial *workload* first empties under the common input; by (4) this takes finite time almost surely. The departure times of original customers in the given initial queue are delayed relative to empty by at most \(W_{\rm in}\), by the FCFS max-plus recursion. Consequently \(Q_t-Q_t^{\emptyset}\) is dominated by \(Q_{\rm in}\) plus empty-start departures during the previous interval of length \(W_{\rm in}\) (truncated at zero). Conditional on the initial list this is stochastically bounded by \(Q_{\rm in}+1+N_B(W_{\rm in})\) by (3), hence its squares are uniformly integrable under (1). In the stationary queue, \(W_\pi\) has finite second moment by the Pollaczek–Khinchine geometric sum of equilibrium services, and \(Q_\pi\) has finite second moment by expansion of the count pgf (2015 equation (20)) at one, using \(m_3<\infty\). That pgf applies to the stationary time count as well as the post-departure Palm count by level crossings and PASTA: at any level, the arrival upcrossing rate equals the departure downcrossing rate, counting intermediate levels in a simultaneous batch. Thus \(Q_t^{\emptyset}\le Q_t^\pi\), whose squares have one fixed integrable law. Coalescence and uniform integrability now give
\[
  \mathbb E|Q_t-Q_t^\pi|^2\to0,\qquad
  \operatorname{Var}Q_t\to\operatorname{Var}Q_\pi,\qquad
  \operatorname{Cov}(Q_{\rm in},Q_t)\to0,                                 \tag{5}
\]
where \(Q_t^\pi\) is independent of \(Q_{\rm in}\). The initial workload also gives a uniform moment bound in time: \(W_t \le W_t^\pi+W_{\rm in}\) by the workload reflection inequality, so \(\sup_t\mathbb EW_t^2<\infty\).

## 2. The arrival-count covariance and exact finite intercept

Let \(\Delta_sQ(t)\) be the increase in \(Q_t\) when one extra arrival with an independent fresh mark \(B'\) is inserted at time \(s\le t\). All earlier customer departure times are unchanged, and each later original customer's departure shifts by a number in \([0,B']\) by the FCFS recursion. Thus \(\Delta_sQ(t)\ge0\) and is bounded by one plus the number of *post-insertion original* departures in \((t-B',t]\). As in (3), conditional on the insertion state and \(B'\), this count is bounded by one first departure plus a fresh renewal count over length \(B'\). The first such departure is selected without using the as yet unused service lengths after it. The increase is zero once the augmented queue started from workload \(W_s+B'\) empties, which also clears the baseline queue.

With \(r=t-s\), Hölder with powers \(3,3/2\), (3), and (4) give for \(r\ge1\),
\[
 \mathbb E[\Delta_sQ(t)\mid\text{state at }s,B']
 \le C(1+B') \frac{(1+W_s+B')^{4/3}}{r^{4/3}} .
\]
For \(0\le r<1\) the renewal bound alone suffices. The independence of \(B'\) from \(W_s\), finite \(m_3\), and the uniform second workload moment show
\(\mathbb E\Delta_s Q(s+r)\le C'(1+r)^{-4/3}\) uniformly in \(s,r\ge0\). For fixed \(r\), \(\mathbb E\Delta_s Q(s+r)\to\mathbb E\Delta_0 Q_\pi(r)\) as \(s\to\infty\): the baseline states agree eventually under the stationary coupling above, and using the same inserted mark then gives identical responses. The uniform third-moment bound from (3) ensures uniform integrability for that comparison.

Writing \(A(0,t]\) for the Poisson arrival count, the marked Poisson add-one (Mecke) identity now yields
\[
 \operatorname{Cov}(A(0,t],Q_t)=\lambda\int_0^t\mathbb E\Delta_sQ(t)\,ds
          \ \longrightarrow\ \lambda\int_0^\infty\mathbb E\Delta_0Q_\pi(r)\,dr .
                                                                            \tag{6}
\]
The finite-window identity follows by counting each arrival and comparing the rate-\(\lambda\) integral with and without an extra independent mark. All expectations are finite by the count second moments. The limit uses dominated convergence with the integrable bound in lag \(r\). Thus the key existence question is settled without inferring a real-time limit from just a Laplace-transform limit.

For exact evaluation, write \(W^+(r),W^0(r)\) for stationary baseline workload perturbed by the extra arrival at zero and the unperturbed workload, and \(\Delta W=W^+-W^0\), with \(0\le\Delta W\le B'\). By FCFS, integrating the difference of the two queue counts gives the inserted job's own sojourn \(W_\pi+B'\) plus the delays of all later original jobs. Each such delay equals the workload difference seen just before that arrival. Poisson compensation (first on bounded time windows, then by monotone convergence) therefore gives
\[
 \mathbb E\int_0^\infty\Delta_0Q_\pi(r)\,dr
          =w+m_1+\lambda\mathbb E\int_0^\infty\Delta W(r)\,dr.
\]
The difference \((W^+)^2-(W^0)^2\) drains at rate \(2\Delta W\) between arrivals, even if the lower workload is zero, and jumps by \(2B_i\Delta W(T_i^-)\) at a shared arrival. Compensate again to obtain
\[
 \mathbb E\{(W^+(t))^2-(W^0(t))^2\}
       = 2m_1w+m_2-2(1-\rho)\mathbb E\int_0^t\Delta W(r)\,dr.
\]
The left side tends to zero by eventual coalescence and uniform integrability: it is at most \(2B'W^0(t)+(B')^2\), with a fixed integrable distribution as the stationary baseline is independent of \(B'\). This proves that (6)'s limit is exactly the correction inside (2) multiplied by \(\lambda\). Finally use flow conservation
\(D(0,t]=A(0,t]+Q_{\rm in}-Q_t\), independence of \(Q_{\rm in}\) and the future arrival count, and (5). This proves (2), including the previously conditional existence of the stable intercept. Expanding the stationary count pgf gives the same stationary expression as 2015 Proposition 6; no novelty is claimed for that conditional value.

## 3. Overloaded deterministic service: failure of a constant intercept

Take deterministic unit service, Poisson \(\lambda>1\), and an empty start. A busy attempt is infinite with probability \(p>0\), the survival probability of the Poisson\((\lambda)\) service-offspring Galton–Watson tree. The idle intervals before successive busy attempts are i.i.d. exponential of rate \(\lambda\), independent of those attempts. Hence the number of idle intervals up to and including the last is geometric of parameter \(p\), and the total idle time \(I_\infty\) is \({\rm Exp}(\lambda p)\). This follows either by summing their Laplace transforms or by thinning attempts on the idle clock. After the final busy start no more idle time is incurred.

At every time, \(D(0,t]=\lfloor t-I(t)\rfloor\), since each departure completes one unit of actual service from the empty start. Thus \(D(0,t]=\lfloor t-I_\infty\rfloor\) eventually almost surely, and the difference tends to zero in \(L^2\), dominated in absolute value by \(I_\infty+1\). Both centered values after subtracting the deterministic \(\lfloor t\rfloor\) are uniformly square-integrable, so their variances differ by \(o(1)\).

For \(u=\{t\}\in[0,1)\), put \(r=e^{-\lambda p}\) and \(q=e^{-\lambda p u}\). The variable \(\lfloor u-I_\infty\rfloor\) is zero with probability \(1-q\); on the other event, by exponential memorylessness it is \(-1-G\), with geometric \(G\) on zero-inclusive integers and \(\Pr(G\ge n)=r^n\). Thus
\[
 \operatorname{Var}D(0,t]
       =\frac{q(1+r-q)}{(1-r)^2}+o(1).
\]
At \(u=0\) this is asymptotically \(r/(1-r)^2\), and every fixed \(0<u<1\) gives a strictly larger limit, since \(r<q<1\). The conjectured slope is zero for unit deterministic service; indeed the variance is bounded, but there is **no constant intercept**. This fits its finite-third-moment and empty-start assumptions. The obstruction is the real-time lattice phase, and no extrapolation to general overloaded nonlattice input is made.
